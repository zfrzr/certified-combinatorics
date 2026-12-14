"""Repository root discovery independent of directory nesting depth."""
from pathlib import Path


def repo_root(start: Path | str | None = None) -> Path:
    """Walk upward from `start` (or this file) to locate the directory containing `lakefile.toml`."""
    cur = Path(start).resolve() if start is not None else Path(__file__).resolve()
    if cur.is_file():
        cur = cur.parent
    for candidate in (cur, *cur.parents):
        if (candidate / "lakefile.toml").exists():
            return candidate
    for candidate in (cur, *cur.parents):
        if (candidate / ".git").exists():
            return candidate
    raise RuntimeError(f"Could not locate repository root (lakefile.toml) from {cur}")
