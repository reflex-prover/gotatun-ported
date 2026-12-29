#!/usr/bin/env python3
"""Audit raw line changes and separately compare normalized executable functions.

  scripts/wg/port_diff.py <upstream src> [--show [name]]

The line ledger covers declarations, signatures, attributes, proofs and tests too.
The second pass classifies executable changes using the readings in port-audit.md.
Both passes fail on missing or stale rows, also in display mode.
"""
import difflib
import hashlib
import os
from pathlib import Path
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
CASE = os.path.join(HERE, "..", "..")
PORT = os.path.join(CASE, "src/ports/wg")
AUDIT = os.path.join(CASE, "docs/ghost-log/wg/port-audit.md")
# Upstream's files and the port's, by the name the rows use.
FILES = {
    "lib.rs": (["lib.rs"], ["tunn.rs"]),
    "timers.rs": (["timers.rs"], ["timers.rs"]),
    "handshake.rs": (["handshake.rs"], ["handshake.rs"]),
    "session.rs": (["session.rs"], ["session.rs"]),
    "index_table.rs": (["index_table.rs"], ["index_table.rs"]),
    "psk.rs": (["psk.rs"], ["psk.rs"]),
    "errors.rs": (["errors.rs"], ["errors.rs"]),
    # stand-ins for libraries: every function is the port's own
    "bytes.rs": ([], ["bytes.rs"]),
    "packet.rs": ([], ["packet.rs"]),
    "time.rs": ([], ["time.rs"]),
    "x25519.rs": ([], ["x25519.rs"]),
    "lock.rs": ([], ["lock.rs"]),
    "ring.rs": ([], ["ring.rs"]),
}
# These are also in the line ledger. They have no upstream counterparts.
DRIVERS = ["host.rs", "journal.rs", "notes.rs", "run.rs", "exec_bridge.rs", "published.rs", "contracts.rs", "definitions.rs", "mod.rs"]
# The port spells out these trait methods as inherent methods (T5).
INHERENT = {("IndexTable", "clone"): "Clone", ("TimerParams", "default"): "Default",
            ("ReceivingKeyCounterValidator", "default"): "Default"}
TOKEN = re.compile(r"""b?"(?:\\.|[^"\\])*"|b?'(?:\\.[^']*|[^'\\])'|'\w+|\d[\w.]*(?<!\.)|\w+|=>|->|::|==|!=|<=|>=|&&|\|\||\.\.=?|[-+*/%]=|\S""", re.S)
TAG = re.compile(r"\[port, (T\d+)\]|\[fix (F\d+)\]")


# Upstream's text is read with these applied, everywhere: the same rewrites the port made (port-audit.md, "Read as the same").
READINGS = [
    # log lines
    (r'\b(?:tracing::)?(?:trace|debug|warn|info|error)!\((?:[^()"]|"(?:\\.|[^"\\])*"|\([^()]*\))*\);', ""),
    # a packet in its buffer, as the message; its integers without `get`
    (r"\bPacket<(\w+)>", r"\1"),
    (r"\b(sender_idx|receiver_idx|counter)\.get\(\)", r"\1"),
    # the timers, by name; a range of the parameters by its ends
    (r"\bTimerName::(?=Time)", ""),
    (r"\b(self(?:\.timers)?)\[(Time\w+)\] = ([^;]*);", r"\1.set(\2, \3);"),
    (r"\b(self(?:\.timers)?)\[(Time\w+)\]", r"\1.get(\2)"),
    (r"\*(\w+(?:\.\w+)*)\.(start|end)\(\)", r"\1.\2"),
    (r"\|p\| &p\.", "self.timers.params."),
    (r"\bDuration::ZERO\b", "0"),
    (r"\bsuper::(N_SESSIONS)\b", r"\1"),
    # the counters of the statistics wrap, as they do in a release build
    (r"\bself\.([tr]x_bytes) \+= ([^;]*);", r"self.\1 = self.\1.wrapping_add(\2);"),
    # lengths by their numbers
    (r"\bKEY_LEN\b", "32"), (r"\bTIMESTAMP_LEN\b", "12"), (r"\bN_WORDS as usize\b", "128"),
    # `HandshakeInit(p) => ..., x => {}` in one order of the arms
    (r"\bmem::replace\(", "replace("),
]
# The port's text: the host as a type argument and a last parameter, and wire integers without `get`.
PORT_READINGS = [
    (r"<R: Rng, H: Host>|<H: Host, R: Rng>|<H: Host>", ""),
    (r"::<H>", ""),
    (r"(?:, |\n\s*)?\bhost: &(?:mut )?H,?", ""),
    (r",? ?\b(?<!&mut )(?<!&)host\b(?=\))", ""),
]


def strip_comments(text):
    out = []
    for line in text.split("\n"):
        quoted = False
        for i, c in enumerate(line):
            if c == '"' and line[i - 1:i] != "\\" and line[i - 1:i + 2] != "'\"'":
                quoted = not quoted
            if not quoted and line.startswith("//", i):
                line = line[:i]
                break
        out.append(line)
    return "\n".join(out)


def close(tokens, i):
    """The index after the bracket that closes the one at i."""
    depth = 0
    while True:
        depth += (tokens[i] in "([{") - (tokens[i] in ")]}")
        i += 1
        if depth == 0:
            return i


def erase_contracts(text):
    """Drop requires / ensures / invariant / decreases up to the line that opens the body (`{` alone, by the port's
    layout)."""
    out, skipping = [], False
    for line in text.split("\n"):
        if re.match(r"\s*(requires|ensures|invariant|invariant_except_break|decreases)\b", line):
            skipping = True
        if skipping and re.match(r"\s*\{\s*$", line):
            skipping = False
        if not skipping:
            out.append(line)
    return "\n".join(out)


def erase_proofs(text):
    while m := re.search(r"\bproof \{", text):
        i, depth = m.end(), 1
        while depth:
            depth += (text[i] == "{") - (text[i] == "}")
            i += 1
        text = text[:m.start()] + text[i:]
    return text


def erase_ghost(t):
    out, i = [], 0
    while i < len(t):
        if t[i] == "let" and t[i + 1] in ("ghost", "tracked"):
            while t[i] != ";":
                i = close(t, i) if t[i] in "([{" else i + 1
            i += 1
        elif (t[i] == "Ghost" or t[i] == "Tracked" and t[i - 1] != ":") and t[i + 1] == "(":  # not the tracked field of an index
            i = close(t, i + 1)
            if i < len(t) and t[i] == ":":  # a parameter: its type goes too
                depth = 0
                while not (depth == 0 and t[i] in ",)"):
                    depth += (t[i] in "<(") - (t[i] in ">)")
                    i += 1
            if out[-1] == ",":
                out.pop()
        elif t[i:i + 4] == ["self", ".", "journal", "."] and t[i + 4] in ("act", "act_with"):
            i = close(t, i + 5) + 1
        elif t[i:i + 2] == ["assert", "("] or t[i:i + 2] == ["assert", "forall"]:
            while t[i] != ";" and not (t[i] == "by" and t[i + 1] == "{"):
                i = close(t, i) if t[i] in "([{" else i + 1
            i = close(t, i + 1) if t[i] == "by" else i + 1
            if i < len(t) and t[i] == ";":
                i += 1
        elif t[i] == "->" and t[i + 1] == "(" and t[i + 3] == ":":
            end = close(t, i + 1)
            out += ["->"] + t[i + 4:end - 1]
            i = end
        else:
            out.append(t[i])
            i += 1
    return out


def normal(t):
    """Layout only: trailing commas, and the visibility of items."""
    out = []
    for i, x in enumerate(t):
        if x == "," and i + 1 < len(t) and t[i + 1] in ")]}":
            continue
        out.append(x)
    return out


def functions(root, path, port):
    """{(impl type, name): (tokens, tags)} of a file."""
    text = open(os.path.join(root, path)).read()
    if not port:
        text = re.split(r"\n#\[cfg\(test\)\]\nmod \w+ \{", text)[0]
    lines, found = text.split("\n"), {}
    owner = ""
    i = 0
    while i < len(lines):
        line = lines[i]
        if port and re.match(r"pub trait \w+ \{", line):
            # a contract with the host: declarations only
            while lines[i] != "}":
                if re.match(r"    \{", lines[i]):
                    sys.exit(f"{path}: a method of a host trait has a body")
                i += 1
            continue
        m = re.match(r"(\s*)(?:unsafe )?(?:impl|trait|pub trait|pub\(crate\) trait)(?:<[^{]*?>)?\s+(.*?)\s*(?:where.*)?\{?\s*$", line)
        if m and re.match(r"\s*(impl|trait|pub)", line) and " fn " not in line:
            trait, _, ty = m[2].rpartition(" for ")
            owner = ty.split("<")[0].strip()
            if trait:
                owner += " as " + trait
        if re.match(r"\}", line):
            owner = ""
        m = re.match(r"(\s*)(?:pub(?:\(\w+\))? )?((?:open |closed |uninterp |broadcast )*(?:spec|proof) )?(?:const )?fn (\w+)", line)
        if m:
            # up to the `}` at the function's own indentation, or a one-line body
            j = i
            while not (re.match(re.escape(m[1]) + r"\}", lines[j]) or (j == i and re.search(r"[;}]\s*$", line)) or re.match(re.escape(m[1]) + r"(\) .*|.*);\s*$", lines[j]) and "{" not in "".join(lines[i:j + 1])):
                j += 1
            head = i
            while head > 0 and re.match(r"\s*(//|#\[)", lines[head - 1]):
                head -= 1
            body = "\n".join(lines[i:j + 1])
            if not m[2]:
                tags = {a or b for a, b in TAG.findall("\n".join(lines[head:j + 1]))}
                code = strip_comments(body)
                if port:
                    code = re.sub(r"\bhide\([\w:]+\);", "", erase_contracts(erase_proofs(code)))
                    for a, b in PORT_READINGS:
                        code = re.sub(a, b, code, flags=re.S)
                    code = re.sub(r"\belse \{\s*\}", "", code)
                else:
                    for a, b in READINGS:
                        code = re.sub(a, b, code, flags=re.S)
                name = f"{path}: {m[3]}"
                tokens = TOKEN.findall(re.sub(r"#\[[^\n]*\]", "", code))
                if port:
                    try:
                        tokens = erase_ghost(tokens)
                    except IndexError:
                        sys.exit(f"{name}: unbalanced\n{code}")
                if tokens[0] == "pub":
                    tokens = tokens[close(tokens, 1) if tokens[1] == "(" else 1:]
                key = (owner, m[3])
                if port and key in INHERENT:
                    key = (owner + " as " + INHERENT[key], m[3])
                if key in found:
                    sys.exit(f"{path}: duplicate function {key}")
                found[key] = (normal(tokens), tags)
            i = j
        i += 1
    return found


def audited():
    """{function: tags, or None when it is not ported} from the tables of port-audit.md."""
    rows = {}
    for line in open(AUDIT):
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) < 3 or not cells[0].startswith("`"):
            continue
        for name in re.findall(r"`([^`]+)`", cells[0]):
            if name in rows:
                sys.exit(f"{name}: duplicate ledger row")
            rows[name] = None if cells[1] == "not ported" else set(re.findall(r"[TF]\d+", cells[1]))
    return rows


def hunks(up_dir):
    """Raw, zero-context ranges before any erasure. Split added files at executable
    functions so that a file tag cannot stand in for an unaudited helper."""
    for name, (pins, files) in list(FILES.items()) + [(x, ([], [x])) for x in DRIVERS]:
        a = Path(up_dir, pins[0]).read_bytes().splitlines(True) if pins else []
        b = Path(PORT, files[0]).read_bytes().splitlines(True)
        tests = next((i for i, line in enumerate(a) if line.startswith(b"#[cfg(test)]")
                      and a[i + 1].startswith(b"mod ")), len(a))
        # Do not align a test or an isolated blank/brace with protocol code.
        def layout(line):
            return line.strip() in (b"", b"}", b"{", b"},", b");", b"///")
        edits = difflib.SequenceMatcher(layout, a[:tests], b, autojunk=False).get_opcodes()
        if tests < len(a):
            edits.append(("delete", tests, len(a), len(b), len(b)))
        for op, lo, hi, start, end in edits:
            if op == "equal":
                continue
            cuts = [start]
            if not pins:
                cuts.extend(i for i in range(start + 1, end)
                            if re.match(rb"^\s*(?:pub(?:\(super\))? )?(?:const )?fn \w+", b[i]))
            cuts.append(end)
            for left, right in zip(cuts, cuts[1:]):
                before, after = b"".join(a[lo:hi]), b"".join(b[left:right])
                digest = hashlib.sha256(before + b"\0" + after).hexdigest()[:20]
                key = f"{name} {lo+1}+{hi-lo} {left+1}+{right-left} {digest}"
                yield key, before.decode(), after.decode()


def check_hunks(up_dir, errors, show, only):
    doc = Path(AUDIT).read_text()
    defined = set(re.findall(r"^\| ([TF]\d+) \|", doc, re.M))
    for path in Path(PORT).rglob("*.rs"):
        tags = {a or b for a, b in TAG.findall(path.read_text())}
        if tags - defined:
            errors.append(f"{path.name}: undefined tags {sorted(tags - defined)}")
    recorded = {}
    for row in doc.splitlines():
        if not row.startswith("| H "):
            continue
        key, labels = row[4:].strip("| ").split(" | ")
        tags = {a or b for a, b in TAG.findall(labels)}
        if key in recorded or not tags or tags - defined or TAG.sub("", labels).strip():
            errors.append(f"invalid hunk row: {row}")
        recorded[key] = tags
    count = removed = added = 0
    for key, before, after in hunks(up_dir):
        count += 1
        removed += len(before.splitlines())
        added += len(after.splitlines())
        if show and (only is None or only in key):
            print(f"@@ {key} @@")
            for sign, block in [("-", before), ("+", after)]:
                for line in block.splitlines():
                    print(sign + line)
        tags = recorded.pop(key, set())
        if not tags or any((a or b) not in tags for a, b in TAG.findall(after)):
            errors.append(f"{key}: missing hunk or tags")
        # These omitted declarations have no surviving port text to carry their tags.
        if re.search(r"\bfn (estimate_loss|current_packet_cnt)\s*\(", before) and "T12" not in tags:
            errors.append(f"{key}: loss estimation deletion requires T12")
        if key.startswith("index_table.rs ") and re.search(r"\bfn drop\s*\(", before) and "T7" not in tags:
            errors.append(f"{key}: external teardown omission requires T7")
    for key in recorded:
        errors.append(f"{key}: stale hunk")
    print(f"{count} raw hunks, {removed} upstream lines, {added} port lines, {len(defined)} defined tags")


def main():
    up_dir = sys.argv[1]
    show = "--show" in sys.argv
    only = sys.argv[-1] if show and sys.argv[-1] != "--show" else None
    rows, used, errors = audited(), set(), []
    verbatim = changed = missing = own = 0
    listed = {x for _, ours in FILES.values() for x in ours} | set(DRIVERS)
    for d, _, names in os.walk(PORT):
        for x in names:
            x = os.path.relpath(os.path.join(d, x), PORT)
            if x.endswith(".rs") and x not in listed:
                errors.append(f"{x}: a file of the port that is not compared")
    check_hunks(up_dir, errors, show, only)
    for f, (theirs, ours) in FILES.items():
        up, port = {}, {}
        for x in theirs:
            up.update(functions(up_dir, x, False))
        for x in ours:
            port.update(functions(PORT, x, True))
        if not theirs:
            own += len(port)
            used.add(f)
            head = open(os.path.join(PORT, f)).read()
            tags = {a or b for a, b in TAG.findall(head)}
            if not tags or rows.get(f) != tags:
                errors.append(f"{f}: tags {sorted(tags)}, audited as {sorted(rows.get(f) or [])}")
            continue
        for key in sorted(set(up) | set(port)):
            name = f"{f}: {key[0]}::{key[1]}" if key[0] else f"{f}: {key[1]}"
            a, (b, tags) = up.get(key, (None, None))[0], port.get(key, (None, set()))
            if a == b:
                verbatim += 1
                used.add(name)
                if not tags or rows.get(name) != tags:
                    errors.append(f"{name}: normalized equal, tags {sorted(tags)}, need a matching audit row")
                continue
            used.add(name)
            if show and (only is None or only in name):
                print(f"--- {name}  tags {sorted(tags)}")
                if a and b:
                    for tag, i1, i2, j1, j2 in difflib.SequenceMatcher(a=a, b=b, autojunk=False).get_opcodes():
                        if tag != "equal":
                            print(f"    - {' '.join(a[i1:i2])}\n    + {' '.join(b[j1:j2])}")
                else:
                    print("    upstream only" if a else "    port only")
            if b is None:
                missing += 1
                if name not in rows or rows[name] is not None:
                    errors.append(f"{name}: not in the port, and no `not ported` row")
                continue
            changed += a is not None
            own += a is None
            if not tags:
                errors.append(f"{name}: differs and carries no tag")
            elif rows.get(name) != tags:
                errors.append(f"{name}: tags {sorted(tags)}, audited as {sorted(rows[name]) if rows.get(name) else rows.get(name, 'no row')}")
    for name in sorted(set(rows) - used):
        errors.append(f"{name}: a row for no difference")
    print(f"{verbatim} functions normalized equal, {changed} changed, {own} only in the port, {missing} not ported")
    if errors:
        print("\n".join(errors))
        sys.exit(1)
    if verbatim + changed == 0:
        sys.exit("nothing compared")


if __name__ == "__main__":
    main()
