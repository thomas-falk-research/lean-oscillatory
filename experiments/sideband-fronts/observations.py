# SPDX-License-Identifier: Apache-2.0
"""Read only published numeric cells in the pinned Strathclyde files, including cached values."""
from hashlib import sha256
from pathlib import Path
from xml.etree import ElementTree
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parent


def rows(figure, start, count):
    matches = [(digest, ROOT / name) for digest, name in
               (line.split() for line in (ROOT / 'INPUTS.sha256').read_text().splitlines())
               if f'_{figure}_' in name]
    [(digest, path)] = matches
    if sha256(path.read_bytes()).hexdigest() != digest:
        raise ValueError(f'workbook digest mismatch for {figure}')
    with ZipFile(path) as book:
        sheet = ElementTree.fromstring(book.read('xl/worksheets/sheet1.xml'))
    for row in sheet.findall('.//{*}row'):
        if int(row.get('r')) == 1:
            continue
        cells = {c.get('r')[0]: c.findtext('{*}v') for c in row.findall('{*}c')
                 if c.get('t', 'n') == 'n' and c.findtext('{*}v') is not None}
        if start in cells:
            yield [cells[chr(ord(start) + i)] for i in range(count)]
