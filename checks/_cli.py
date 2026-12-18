"""The command line that all check modules share."""
from __future__ import annotations

import argparse
import time
from typing import Callable, Dict, Optional, Sequence


def format_stats(stats: Dict[str, int]) -> str:
    return ", ".join("%s %s" % (format(value, ","), name.replace("_", " "))
                     for name, value in stats.items())


def timed(name: str, run: Callable[..., Dict[str, int]], *args, **kwargs) -> Dict[str, int]:
    """Run one check, print one line, and return the counts."""
    start = time.perf_counter()
    stats = run(*args, **kwargs)
    options = ["--" + key.replace("_", "-") + ("" if value is True else " %s" % value)
               for key, value in kwargs.items() if value]
    label = " ".join([name] + [str(a) for a in args] + options)
    print("%s: %s; all checks passed (%.1f s)"
          % (label, format_stats(stats), time.perf_counter() - start), flush=True)
    return stats


def main(name: str, run: Callable[..., Dict[str, int]], description: str,
         flag: Optional[str] = None, flag_help: str = "",
         argv: Optional[Sequence[str]] = None) -> None:
    parser = argparse.ArgumentParser(prog="python -m checks." + name,
                                     description=description,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("n", type=int, nargs="+",
                        help="check all posets with n elements")
    if flag:
        parser.add_argument("--" + flag.replace("_", "-"), action="store_true", help=flag_help)
    args = parser.parse_args(argv)
    for n in args.n:
        kwargs = {flag: getattr(args, flag)} if flag else {}
        timed(name, run, n, **kwargs)
