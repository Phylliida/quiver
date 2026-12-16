"""Recreate the location index in the study. Input: local copies of the five
PDFs (filenames below). Requires Python 3.10+ and Poppler's pdftotext.
No network access. The index contains no extracts from the papers.
"""
from collections import defaultdict
import hashlib
from pathlib import Path
import re
import subprocess
import sys

CORPUS = [
    ('0004083', 1, 19, '0c27a90710059f26'),
    ('1005.1086', 1, 16, '42c4893cb1668fd3'),
    ('0104151', 1, 31, 'e53f5220c9fdbf6d'),
    ('2406.03604', 5, 20, 'd096f0432f2da4b2'),
    ('1608.05735', 5, 36, '2fc0686caf900608'),
]


def analyze(pdf,lo,hi,signature):
    digest = hashlib.sha256(pdf.read_bytes()).hexdigest()
    print(pdf.name, digest[:16], 'same file' if digest.startswith(signature) else 'check version')
    raw = subprocess.check_output(['pdftotext','-layout',str(pdf),'-']).decode('utf8')
    pages = raw.rstrip().split('\f')
    marks = [(i,p.count('?')) for i,p in enumerate(pages,1) if lo<=i<=hi and '?' in p]
    print(f'  Literal ? between PDF pages {lo} and {hi} inclusive: {sum(n for _,n in marks)}. Pages and counts: {marks}')
    hits = defaultdict(list)
    for i,p in enumerate(pages,1):
        for k in re.findall(r'\bExample\s+(\d+\.\d+(?:\.\d+)?)\b', p):
            hits[k].append(i)
    print('  All explicit singular numeric Example labels with hits on distinct pages (whole PDF):')
    for key,values in hits.items():
        if len(set(values))>1:
            print(f'  {key}:',', '.join(map(str,sorted(set(values)))))


if __name__=='__main__':
    if len(sys.argv)!=2:
        raise SystemExit('usage: python3 -I -B map_examples.py DIRECTORY_WITH_PDFS')
    directory=Path(sys.argv[1])
    for name,lo,hi,signature in CORPUS:
        analyze(directory/(name+'.pdf'), lo,hi,signature)
