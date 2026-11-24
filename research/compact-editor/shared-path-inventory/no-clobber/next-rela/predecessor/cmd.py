#!/usr/bin/env python3
"""File adapter for the compared search-path relation."""
import argparse
from pathlib import Path
import sys
sys.dont_write_bytecode=True
from place import place

parser=argparse.ArgumentParser()
parser.add_argument('--output',type=Path)
parser.add_argument('--set-rpath')
parser.add_argument('--print-rpath',action='store_true')
parser.add_argument('--force-rpath',action='store_true')
parser.add_argument('--no-sort',action='store_true')
parser.add_argument('input',type=Path)
args=parser.parse_args()
src=args.input.read_bytes()
if args.print_rpath:
    sys.stdout.buffer.write(place(src,None)+b'\n')
if args.set_rpath is not None:
    (args.output or args.input).write_bytes(place(src,args.set_rpath.encode(),args.force_rpath))
