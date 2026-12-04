"""Match the four-colour source closure and the presence of all its build products."""
import argparse
import hashlib
from pathlib import Path

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fourcolor_source",type=Path)
    args=parser.parse_args()
    root=args.fourcolor_source
    target=root/".lake/build/lib/lean"
    inventory=Path(__file__).resolve().parents[1]/"dependencies/fourcolor-sources.sha256"
    count=0
    for line in inventory.read_text().splitlines():
        expected,relative=line.split()
        if hashlib.sha256((root/relative).read_bytes()).hexdigest()!=expected:
            raise ValueError(f"Source mismatch in {relative}")
        if not (target/Path(relative).with_suffix(".olean")).is_file():
            raise ValueError(f"Missing module for {relative}")
        count+=1
    if count!=821:raise ValueError("Incomplete source inventory")
    print(f"All {count} four-colour module sources match the pinned build inventory and have compiled objects.")

if __name__=="__main__":main()
