# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
# SPDX-License-Identifier: Apache-2.0
"""Probe the integer detector band on two finite grids. Floating point only."""

import argparse
from itertools import product
import json
from math import ceil, sqrt

import numpy as np
from scipy.special import jv


def grid(exterior):
    if exterior:
        for t, sign in product((4096, 32768), (-1, 1)):
            for step in (t ** (-1 / 3), 0.06, 0.08):
                for shift in (-step, step):
                    yield t, sign, shift, (-4, -1, 0, 1, 4)
    else:
        for t, sign in product((8, 64, 512, 4096), (-1, 1)):
            step = 0.1 * t ** (-1 / 3)
            for shift in (0.0, -0.02, 0.02, -step, step):
                yield t, sign, shift, (-1, 0, 1)


def direct(t, alpha, n):
    """Sample the original k1,k2 square independently of the reduction."""
    k = 2 * np.pi * np.arange(n) / n
    phase = np.cos(k[:, None]) + np.cos(k) + alpha * np.cos(k[:, None] + k)
    return np.fft.ifft2(np.exp(1j * t * phase))


def line(t, alpha, m, j, n):
    u = 2 * np.pi * np.arange(n) / n
    transverse = (-1) ** m * jv(2 * m, 2 * t * np.cos(u))
    return np.fft.ifft(transverse * np.exp(1j * t * alpha * np.cos(2 * u)))[(2 * j) % n]


def weights(n):
    """Law of the sum of two independent differences of uniform indices."""
    uniform = np.full(n, 1 / n)
    diff = np.convolve(uniform, uniform[::-1])
    return np.convolve(diff, diff)


def rows(exterior):
    for t, sign, shift, offsets in grid(exterior):
        alpha = sign / (2 * sqrt(2)) + shift
        d = t ** (-1 / 6) * max(1.0, abs(shift) * t ** (1 / 3)) ** (-0.25)
        center = t * sqrt(1 - 4 * alpha**2)
        square = direct(t, alpha, 16 * t) if t <= 64 else None
        radius = ceil(2 / d)
        j = np.arange(-radius, radius + 1)
        w = weights(ceil(1 / d))
        support = np.abs(j) <= len(w) // 2
        if not (np.all(np.abs(j[support]) < 2 / d) and abs(w.sum() - 1) < 1e-14):
            raise ArithmeticError("window support or mass")
        for offset in offsets:
            m = round(center + offset * d**(-2) / 4)
            fine = line(t, alpha, m, j, 32 * t)
            drift = np.max(np.abs(fine - line(t, alpha, m, j, 16 * t)))
            error = None
            if square is not None:
                other = square[(m + j) % len(square), (-m + j) % len(square)]
                error = float(np.max(np.abs(fine - other)))
            if not (drift < 1e-8 and (error is None or error < 1e-8)):
                raise ArithmeticError((t, alpha, m, drift, error))
            z = fine * sqrt(t) / d
            yield dict(t=t, sign=sign, shift=shift, alpha=alpha, d=d, m=m, offset=offset,
                       in_band=bool(abs(m - center) <= d**(-2)), j0=float(abs(z[radius])),
                       weighted=float(abs(w @ z[support])), peak=float(max(abs(z[support]))),
                       broad=float(max(abs(z))), abs_j=int(abs(j[np.argmax(abs(z))])),
                       drift=float(drift), direct=error)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--exterior", action="store_true", help="run the slower second grid")
    for row in rows(parser.parse_args().exterior):
        print(json.dumps(row, allow_nan=False), flush=True)
