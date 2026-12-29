#!/usr/bin/env python3
"""What Verus does not check of this port, read off its text. Prints each violation as Verus prints an error.

1. The host is what its traits say, and no more: the port has these four traits, none extends another, and no function of theirs has a body.
   (A function with a body of its own could hand anything out, and the contracts of the host, said a second time, would not notice.)
2. The lock is what `surface/lock.txt` says: `lock.rs` is that text but for its comments, and vstd's lock is used nowhere else.
3. Check the log and I/O handles against surface/ghost-sites.txt and the lock and table tokens against surface/token-sites.txt.
4. Every public function is called in `contracts.rs` or `published.rs`, where its contract is said again, by its type and name (`Tunn::reset(t, ..)`), and
   every public constant is named there.
5. Of the standard libraries and of vstd the port uses only the parts in `PARTS`, and only the macros in `MACROS`: nothing that prints, writes or
   sends past the host.
6. What the port consists of is what `surface/api.txt` says: the fields of every type and their types, the constants, what is derived or implemented
   for a type, and the signature of every public function. A new field could hold a message that no log has, and a new impl is a function that no
   contract speaks of. There is no global variable.
7. The text can be read this way: there is no block comment and no string, each item begins a line, an attribute has no space before its bracket, and a
   function is public for all, or for the port only (`pub(super)`).

With --src DIR, read that copy of `src`. With --write, regenerate the three inventories for review."""
import argparse
from pathlib import Path
import re
import sys

MOUNT = "cases/gotatun-ported"
TRAITS = {"host.rs": ["pub trait Host: Sized {", "pub trait Rng: Sized {"], "contracts.rs": ["pub trait Outside: Sized {", "pub trait Dice: Sized {"]}
SAID_AGAIN = ("contracts.rs", "published.rs")
HANDLES = {"GLog": ("new", "new_from", "from_log"), "GHist": ("new",), "TlHandle": ("new",), "IoRec": ("new",)}
TOKENS = {"Turn": ("begin",), "GhostMapAuth": ("new",), "GhostSetAuth": ("new",), "GhostVarAuth": ("new",), "Tracked": ("assume_new",)}

PARTS = {
    "std": ("collections::HashSet", "collections::VecDeque", "sync::Arc"),
    "core": ("mem::replace", "mem::swap"),
    "vstd": ("arithmetic::", "array::group_array_axioms", "bytes::", "modes::tracked_swap", "pervasive::unreached", "prelude::", "resource::", "rwlock::RwLock", "rwlock::{RwLock,",
             "set_lib::set_int_range", "slice::slice_subrange", "std_specs::hash::"),
}
MACROS = ("matches", "seq", "verus")
ATTRIBUTES = ("derive", "verifier::opaque", "verifier::spinoff_prover", "trigger")


def bare(text):
    """The text without its comments; the lines stay where they are. (There are no block comments and no strings: 7.)"""
    return re.sub(r"//.*", "", text)


def constructors(text, types):
    """Yield (offset, spelling) for direct paths, balancing nested type arguments."""
    for m in re.finditer(r"\b(" + "|".join(types) + r")\s*::\s*", text):
        i = m.end()
        if text.startswith("<", i):
            depth = 1
            i += 1
            while depth and i < len(text):
                depth += (text[i] == "<") - (text[i] == ">" and text[i - 1] != "-")
                i += 1
            sep = re.match(r"\s*::\s*", text[i:])
            if not sep:
                continue
            i += sep.end()
        name = re.match(r"\w+", text[i:])
        if name and name.group() in types[m[1]]:
            yield m.start(), re.sub(r"\s+", "", text[m.start():i + name.end()])
    if types is HANDLES:
        for m in re.finditer(r"\bborrow_mut\s*\(\s*\)\s*\.\s*reset\b", text):
            yield m.start(), "borrow_mut().reset"
    else:
        for m in re.finditer(r"\bTurn\s*\{", text):
            if not re.search(r"\b(?:struct|impl)\s*$", text[:m.start()]):
                yield m.start(), "Turn {"


def closing(text, i):
    """The offset after the bracket that closes the one at `i`."""
    depth = 0
    while True:
        depth += (text[i] in "([{") - (text[i] in ")]}")
        i += 1
        if depth == 0:
            return i


def items(text):
    """What `surface/api.txt` has of a file: (offset, line)."""
    found = []

    def add(at, end):
        found.append((at + len(text[at:]) - len(text[at:].lstrip()), " ".join(text[at:end].split())))

    public = r"(?:pub(?:\([^)]*\))?\s+)?"
    for m in re.finditer(r"^[ \t]*" + public + r"(?:tracked\s+|ghost\s+)?(?:struct|enum|union)\s+\w+[^;{(]*", text, re.M):
        end = m.end()
        if text[end] != ";":
            end = closing(text, end)
        add(m.start(), end)
    for m in re.finditer(r"^[ \t]*(?:unsafe\s+)?impl\b[^{]*", text, re.M):
        add(m.start(), m.end())
    for m in re.finditer(r"^[ \t]*" + public + r"type\s+\w+[^;]*;", text, re.M):
        add(m.start(), m.end())
    for m in re.finditer(r"^[ \t]*" + public + r"(?:exec\s+|spec\s+)?(?:const|static)\s+(?!fn\b)(?:mut\s+)?\w+\s*:\s*[^=]*?(?=\s*=|\s+ensures\b|\s*\{)", text, re.M):
        add(m.start(), m.end())
    for m in re.finditer(r"^[ \t]*#!?\[derive\([^\]]*\]|^[ \t]*pub\s+(?:use|mod)\b[^;]*;", text, re.M):
        add(m.start(), m.end())
    for m in re.finditer(r"^[ \t]*pub\s+(?:const\s+|exec\s+|unsafe\s+)*fn\s+\w+", text, re.M):
        end = text.index("(", m.end())
        end = closing(text, end)
        add(m.start(), end + re.search(r"(?=\brequires\b|\bensures\b|\bdecreases\b|\{)", text[end:]).start())
    return sorted(found)


def main():
    args = argparse.ArgumentParser()
    args.add_argument("--src", type=Path, default=Path(__file__).resolve().parents[2] / "src")
    args.add_argument("--write", action="store_true")
    args = args.parse_args()
    port = args.src / "ports/wg"
    texts = {str(p.relative_to(port)): bare(p.read_text()) for p in sorted(port.rglob("*.rs"))}
    bad = []

    def error(what, file, at):
        """`at`: an offset into the text of `file`."""
        bad.append(f"error: {what}\n  --> {MOUNT}/src/ports/wg/{file}:{texts[file].count(chr(10), 0, at) + 1}")

    def of(name):
        return [line for line in (port / "surface" / name).read_text().splitlines() if line and not line.startswith("#")]

    # 1. the traits
    for file, text in texts.items():
        heads = [m for m in re.finditer(r"^[^\n]*\btrait\s+\w+[^\n]*", text, re.M)]
        for m in heads:
            if m.group(0).strip() not in TRAITS.get(file, []):
                error("a trait that is not one of the host's, or not as it was", file, m.start())
        if len(heads) < len(TRAITS.get(file, [])):
            error("a trait of the host is gone", file, 0)
        for m in heads:
            depth, i = 0, text.index("{", m.start())
            while True:
                c = text[i]
                if c in "([{":
                    depth += 1
                elif c in ")]}":
                    depth -= 1
                    if depth == 0:
                        break
                elif depth == 1 and re.match(r"\bfn\b", text[i:]) and not text[i - 1].isalnum():
                    # up to the `;` that ends it; a brace that is not of a `match` or an `if` in the contract is a body
                    j, inner, last = i, 0, i
                    while text[j] != ";" or inner:
                        if text[j] in "([":
                            inner += 1
                        elif text[j] in ")]":
                            inner -= 1
                        elif text[j] == "{" and not inner:
                            # `match x { .. }` in a contract: skip it, if it is one
                            k, d = j, 0
                            while True:
                                d += {"{": 1, "}": -1}.get(text[k], 0)
                                k += 1
                                if d == 0:
                                    break
                            before = re.split(r"[,;]|\bensures\b|\brequires\b", text[last:j])[-1]
                            if not re.search(r"\bmatch\b|\bif\b|\belse\b", before):
                                error("a function of the host with a body", file, i)
                                j = k
                                break
                            j, last = k - 1, k
                        j += 1
                    i = j if j > i else i + 1
                    if text[i] in "([{":
                        continue
                i += 1

    # 2. the lock
    lock = [line.rstrip() for line in texts["lock.rs"].split("\n") if line.strip()]
    said = [line.rstrip() for line in bare((port / "surface/lock.txt").read_text()).split("\n") if line.strip()] if (port / "surface/lock.txt").exists() else []
    if lock != said:
        n = next((i for i, (a, b) in enumerate(zip(lock + [""], said + [""])) if a != b), 0)
        line = lock[n] if n < len(lock) else ""
        error(f"the lock is not what surface/lock.txt says: `{line.strip()}`", "lock.rs", max(0, texts["lock.rs"].find(line)))
    for file, text in texts.items():
        if file != "lock.rs":
            for m in re.finditer(r"\bRwLock\b|\b(?:Write|Read)Handle\b|\bacquire_(?:write|read)\b|\brelease_(?:write|read)\b", text):
                error("vstd's lock, past lock.rs", file, m.start())

    # 3. handle and token sites. Compare counts as well as names.
    def inventory(name, types):
        sites = {}
        for path in sorted(args.src.rglob("*.rs")):
            source = bare(path.read_text())
            file = str(path.relative_to(args.src))
            for at, spelling in constructors(source, types):
                sites.setdefault(f"{file}: {spelling}", []).append((file, source.count("\n", 0, at) + 1))
        lines = [f"{len(sites[k])} {k}" for k in sorted(sites)]
        if args.write:
            (port / "surface" / name).write_text("\n".join(lines) + "\n")
        known = of(name)
        for line in lines:
            if line not in known:
                file, number = sites[line.split(" ", 1)[1]][-1]
                bad.append(f"error: not in surface/{name}: {line}\n  --> {MOUNT}/src/{file}:{number}")
        for line in known:
            if line.split(" ", 1)[1] not in sites:
                error(f"surface/{name} names what is not there: {line}", "mod.rs", 0)
        return sum(map(len, sites.values()))

    handles = inventory("ghost-sites.txt", HANDLES)
    tokens = inventory("token-sites.txt", TOKENS)

    # 4. the public functions and constants
    again = "\n".join(texts[f] for f in SAID_AGAIN)
    for file, text in texts.items():
        if file in SAID_AGAIN:
            continue
        impls = [(m.start(), closing(text, m.end() - 1), m.group(1)) for m in re.finditer(r"^[ \t]*impl\b(?:<[^{]*?>)?\s+(?:[\w:]+(?:<[^{]*?>)?\s+for\s+)?(\w+)[^{]*\{", text, re.M)]
        for m in re.finditer(r"^[ \t]*pub\s+(?:exec\s+)?(?:const\s+|unsafe\s+)*(fn\s+)?(\w+)\s*([:<(])", text, re.M):
            if m.group(1) is None and (m.group(3) != ":" or not re.search(r"\b(?:const|static)\b", m.group(0))):
                continue
            owner = next((name + "::" for a, b, name in impls if a <= m.start() < b), "")
            name = owner + m.group(2)
            if not re.search(r"(?<![\w:.])" + re.escape(name) + (r"\s*(?:::<[^>]*>)?\(" if m.group(1) else r"\b"), again):
                error(f"`{name}` is public, and neither contracts.rs nor published.rs says what it is", file, m.start(2))

    # 5. the libraries
    for file, text in texts.items():
        for m in re.finditer(r"(?<![\w:])(std|core|alloc|vstd|extern|unsafe)\b(?:\s*::\s*([^;()<\s]*))?", text):
            if m.group(2) is None and m.group(1) not in ("extern", "unsafe"):
                continue
            if not any((m.group(2) or "").startswith(p) for p in PARTS.get(m.group(1), ())):
                error(f"a part of the libraries that gates.py does not list: {m.group(0)}", file, m.start())
        for m in re.finditer(r"(?<!\w)(\w+)!\s*[(\[{]", text):
            if m.group(1) not in MACROS:
                error(f"a macro that gates.py does not list: {m.group(1)}!", file, m.start())
        for m in re.finditer(r"\bmacro_rules\b|\bthread_local\b|\bstatic\s+(?:mut\s+|ref\s+)?\w+\s*:|#!?\[\s*(\w+(?:::\w+)*)", text):
            if m.group(1) is None or m.group(1) not in ATTRIBUTES:
                error(f"a macro, a global variable or an attribute that gates.py does not list: {m.group(0)}", file, m.start())

    # 6. the parts
    parts = {file: items(text) for file, text in texts.items() if file not in SAID_AGAIN and file != "lock.rs"}
    now = [f"{file}: {line}" for file, found in parts.items() for _, line in found]
    if args.write:
        (port / "surface/api.txt").write_text("\n".join(now) + "\n")
    known = of("api.txt")
    for file, found in parts.items():
        for at, line in found:
            if now.count(f"{file}: {line}") != known.count(f"{file}: {line}"):
                error(f"not as surface/api.txt has it: {line[:200]}", file, at)
    for line in known:
        if line not in now:
            file = line.split(": ", 1)[0]
            error(f"surface/api.txt names what is not there: {line[:200]}", file if file in texts else "mod.rs", 0)
    if [x for x in known if x in now] != [x for x in now if x in known]:
        error("the parts stand in another order than in surface/api.txt", "mod.rs", 0)

    # 7. the text itself
    ITEM = r"\b(?:impl|struct|enum|union|trait|type|static|mod|use)\b"
    for file, text in texts.items():
        for m in re.finditer(r"/\*|\*/|\"", text):
            error("a block comment or a string, which these rules cannot read", file, m.start())
        for m in re.finditer(ITEM + r"|\bpub\b[^;{}(,]*\bfn\b", text):
            line = text[text.rfind("\n", 0, m.start()) + 1:m.start()]
            if not re.fullmatch(r"[ \t]*(?:pub(?:\(super\))?\s+)?(?:(?:tracked|ghost|unsafe|broadcast)\s+)?", line) and not (m.group(0) == "type" and re.match(r"type V = ", text[m.start():])):
                error(f"an item that does not begin a line: {m.group(0)}", file, m.start())
        for m in re.finditer(r"#\s*!?\s+\[|#\s+!?\s*\[|\bpub\s*\((?!super\))|\br#", text):
            error(f"written in a way that these rules do not read: {m.group(0)}", file, m.start())

    print("\n".join(bad) + ("\n" if bad else "") + f"gates: {len(texts)} files, {handles} handle sites, {tokens} token sites, {len(now)} parts, "
          + f"{len(bad)} errors")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
