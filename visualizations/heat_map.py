#!/usr/bin/env python3
r"""
Reproducible code for the heat-map figure in the paper.

This script contains the precise mathematical definitions of the two
Zak-quasiperiodic sections s_1 and s_2 used in the figure, the affine plane
P, and the numerical plotting procedure.

========================================================================
1. Coordinate convention
========================================================================

The coordinate order on the fundamental cube is

    (x_1, x_2, omega_1, omega_2) in [0,1]^4.

The 2D affine plane used in the figure is

    P(u,v) = (u, v, v, 1-u),        (u,v) in [0,1]^2.

Equivalently,

    P([0,1]^2)
      = { (x_1,x_2,omega_1,omega_2) in [0,1]^4 :
          x_2 = omega_1 and x_1 + omega_2 = 1 }.

On this plane,

    x_1 = u,
    x_2 = v,
    omega_1 = v,
    omega_2 = 1-u.

The common zero marked by the white circles is

    (u,v) = (0.68, 0.38),

which corresponds in [0,1]^4 to

    P(0.68,0.38) = (0.68, 0.38, 0.38, 0.32).

========================================================================
2. Zak transform convention
========================================================================

For f in L^2(R), the 1D Zak transform convention used here is

    Zf(x,omega) = sum_{k in Z} f(x+k) exp(-2*pi*i*k*omega).

For g in L^2(R^2), the 2D Zak transform convention is

    Z_2 g(x_1,x_2,omega_1,omega_2)
      = sum_{k_1,k_2 in Z}
          g(x_1+k_1, x_2+k_2)
          exp(-2*pi*i*(k_1*omega_1 + k_2*omega_2)).

========================================================================
3. Gaussian Zak factor
========================================================================

Let

    gamma(t) = exp(-pi*t^2).

Its Zak transform is

    Zgamma(x,omega)
      = sum_{k in Z} exp(-pi*(x+k)^2) exp(-2*pi*i*k*omega).

Equivalently, using the Jacobi theta function theta_3,

    Zgamma(x,omega)
      = exp(-pi*x^2) theta_3(pi*(i*x - omega), exp(-pi)).

For a,b in R, define the shifted Gaussian Zak factor

    Z_{a,b}(x,omega)
      = exp(2*pi*i*b*x) Zgamma(x-a, omega-b).

This is the Zak transform of the time-frequency shifted Gaussian

    gamma_{a,b}(t) = exp(2*pi*i*b*t) exp(-pi*(t-a)^2).

The unshifted Gaussian Zak transform has a zero at (1/2,1/2). Hence
Z_{a,b} has a zero at

    (x,omega) = (1/2+a, 1/2+b)    modulo Z^2.

In particular, Z_{0.18,-0.12} has a zero at

    (x,omega) = (0.68, 0.38).

========================================================================
4. Periodic zero factors
========================================================================

For p,q in [0,1], define

    R_{p,q}(x,omega)
      = |exp(2*pi*i*x) - exp(2*pi*i*p)|^2
        + |exp(2*pi*i*omega) - exp(2*pi*i*q)|^2.

Equivalently,

    R_{p,q}(x,omega)
      = 4 sin^2(pi*(x-p)) + 4 sin^2(pi*(omega-q)).

This factor is periodic in (x,omega) and vanishes exactly at
(x,omega)=(p,q) modulo Z^2.

========================================================================
5. Definitions of F_1, F_2 and s_1, s_2
========================================================================

First define two one-dimensional Zak-domain sections F_1 and F_2 by

    F_1(x,omega)
      = Z_{0.18,-0.12}(x,omega)
        R_{0.18,0.74}(x,omega)
        R_{0.81,0.79}(x,omega)
        R_{0.32,0.19}(x,omega),

and

    F_2(x,omega)
      = Z_{0.18,-0.12}(x,omega)
        R_{0.21,0.60}(x,omega)
        R_{0.84,0.24}(x,omega)
        R_{0.40,0.14}(x,omega)
        R_{0.56,0.83}(x,omega).

To view these as 2D Zak transforms, let eta(t)=1_{[0,1)}(t). Then
Z eta = 1 on the fundamental interval x in [0,1), almost everywhere.
Thus, on the fundamental cube, the 2D Zak-domain sections are

    s_1(x_1,x_2,omega_1,omega_2) = F_1(x_1,omega_1),
    s_2(x_1,x_2,omega_1,omega_2) = F_2(x_1,omega_1).

More invariantly, the full quasiperiodic extension can be viewed as

    s_j(x_1,x_2,omega_1,omega_2)
      = F_j(x_1,omega_1) * Z eta(x_2,omega_2),       j=1,2,

where the second factor is identically 1 on the chosen fundamental cube.
Consequently, on the plane P,

    s_1(P(u,v)) = F_1(u,v),
    s_2(P(u,v)) = F_2(u,v).

The zeros on the plotted plane are:

    zeros of s_1(P(u,v)):
        (0.68,0.38), (0.18,0.74), (0.81,0.79), (0.32,0.19),

    zeros of s_2(P(u,v)):
        (0.68,0.38), (0.21,0.60), (0.84,0.24),
        (0.40,0.14), (0.56,0.83).

Thus the zero sets have different cardinalities and intersect exactly at

    (u,v) = (0.68,0.38).

========================================================================
6. What is plotted
========================================================================

The figure plots the normalized moduli

    |s_1(P(u,v))| / max_{[0,1]^2} |s_1(P(u,v))|

and

    |s_2(P(u,v))| / max_{[0,1]^2} |s_2(P(u,v))|.

The colorbar is therefore scaled from 0.0 to 1.0. The normalization and
the mild nonlinear color normalization used for visualization do not change the zero sets.

Numerical note: the infinite Gaussian Zak sum is truncated to |k| <= K. With
K=18, the truncation error is visually negligible for this figure because of
Gaussian decay.
"""

from pathlib import Path

import numpy as np
import matplotlib.pyplot as plt
from matplotlib.colors import PowerNorm
from matplotlib.ticker import NullLocator


# ---------------------------------------------------------------------
# Parameters defining the mathematical example
# ---------------------------------------------------------------------

SHARED_ZERO = (0.68, 0.38)
A_SHARED = SHARED_ZERO[0] - 0.5   # 0.18
B_SHARED = SHARED_ZERO[1] - 0.5   # -0.12

S1_EXTRA_ZEROS = [(0.18, 0.74), (0.81, 0.79), (0.32, 0.19)]
S2_EXTRA_ZEROS = [(0.21, 0.60), (0.84, 0.24), (0.40, 0.14), (0.56, 0.83)]


# ---------------------------------------------------------------------
# Zak-domain building blocks
# ---------------------------------------------------------------------

def zak_gaussian(x, omega, K=18):
    """
    Numerically evaluate

        Zgamma(x,omega)
          = sum_{k in Z} exp(-pi*(x+k)^2) exp(-2*pi*i*k*omega),

    using the truncation |k| <= K.
    """
    x = np.asarray(x, dtype=float)
    omega = np.asarray(omega, dtype=float)
    z = np.zeros(np.broadcast(x, omega).shape, dtype=np.complex128)
    for k in range(-K, K + 1):
        z += np.exp(-np.pi * (x + k) ** 2) * np.exp(-2j * np.pi * k * omega)
    return z


def shifted_zak(x, omega, a, b, K=18):
    """
    Evaluate

        Z_{a,b}(x,omega) = exp(2*pi*i*b*x) Zgamma(x-a, omega-b).
    """
    return np.exp(2j * np.pi * b * x) * zak_gaussian(x - a, omega - b, K=K)


def periodic_zero_factor(x, omega, p, q):
    """
    Evaluate the periodic zero factor

        R_{p,q}(x,omega)
          = |exp(2*pi*i*x) - exp(2*pi*i*p)|^2
            + |exp(2*pi*i*omega) - exp(2*pi*i*q)|^2.
    """
    return (
        np.abs(np.exp(2j * np.pi * x) - np.exp(2j * np.pi * p)) ** 2
        + np.abs(np.exp(2j * np.pi * omega) - np.exp(2j * np.pi * q)) ** 2
    )


# ---------------------------------------------------------------------
# Definitions of F_1, F_2 and s_1, s_2
# ---------------------------------------------------------------------

def F1(x, omega, K=18):
    """
    F_1(x,omega) = Z_{0.18,-0.12}(x,omega)
                   R_{0.18,0.74}(x,omega)
                   R_{0.81,0.79}(x,omega)
                   R_{0.32,0.19}(x,omega).
    """
    value = shifted_zak(x, omega, A_SHARED, B_SHARED, K=K)
    for p, q in S1_EXTRA_ZEROS:
        value *= periodic_zero_factor(x, omega, p, q)
    return value


def F2(x, omega, K=18):
    """
    F_2(x,omega) = Z_{0.18,-0.12}(x,omega)
                   R_{0.21,0.60}(x,omega)
                   R_{0.84,0.24}(x,omega)
                   R_{0.40,0.14}(x,omega)
                   R_{0.56,0.83}(x,omega).
    """
    value = shifted_zak(x, omega, A_SHARED, B_SHARED, K=K)
    for p, q in S2_EXTRA_ZEROS:
        value *= periodic_zero_factor(x, omega, p, q)
    return value


def plane_P(u, v):
    """
    The 2D affine plane P(u,v)=(u,v,v,1-u) in [0,1]^4.

    Returns coordinates in the order (x_1, x_2, omega_1, omega_2).
    """
    return u, v, v, 1.0 - u


def s1_on_fundamental_cube(x1, x2, omega1, omega2, K=18):
    """
    s_1 on the fundamental cube [0,1]^4.

    Since the second tensor factor Z eta(x_2,omega_2) equals 1 on the
    fundamental cube, this is simply F_1(x_1,omega_1).
    """
    return F1(x1, omega1, K=K)


def s2_on_fundamental_cube(x1, x2, omega1, omega2, K=18):
    """
    s_2 on the fundamental cube [0,1]^4.

    Since the second tensor factor Z eta(x_2,omega_2) equals 1 on the
    fundamental cube, this is simply F_2(x_1,omega_1).
    """
    return F2(x1, omega1, K=K)


def s1_on_plane(u, v, K=18):
    """Evaluate s_1(P(u,v))."""
    x1, x2, omega1, omega2 = plane_P(u, v)
    return s1_on_fundamental_cube(x1, x2, omega1, omega2, K=K)


def s2_on_plane(u, v, K=18):
    """Evaluate s_2(P(u,v))."""
    x1, x2, omega1, omega2 = plane_P(u, v)
    return s2_on_fundamental_cube(x1, x2, omega1, omega2, K=K)


# ---------------------------------------------------------------------
# Plotting routine
# ---------------------------------------------------------------------

def create_figure(output_dir=None, n=401, K=18):
    """
    Create the heat-map figure and save PNG/PDF outputs.

    Parameters
    ----------
    output_dir : str or pathlib.Path or None
        Directory for output files. If None, saves next to this script.
    n : int
        Number of grid points in each coordinate direction.
    K : int
        Truncation parameter for the Gaussian Zak sum.
    """
    if output_dir is None:
        output_dir = Path(__file__).resolve().parent if "__file__" in globals() else Path.cwd()
    else:
        output_dir = Path(output_dir)
    output_dir.mkdir(parents=True, exist_ok=True)

    # Parameter square [0,1]^2.
    u = np.linspace(0.0, 1.0, n)
    v = np.linspace(0.0, 1.0, n)
    U, V = np.meshgrid(u, v, indexing="xy")

    # Evaluate the two restricted sections.
    S1 = s1_on_plane(U, V, K=K)
    S2 = s2_on_plane(U, V, K=K)

    # Normalized moduli. Each panel is normalized by its own maximum.
    M1 = np.abs(S1)
    M2 = np.abs(S2)
    M1n = M1 / M1.max()
    M2n = M2 / M2.max()

    # Mild nonlinear normalization: gamma > 1 keeps low values darker,
    # making the zero wells slightly more visible without changing the data.
    norm = PowerNorm(gamma=1.15, vmin=0.0, vmax=1.0)

    fig = plt.figure(figsize=(10.2, 4.35), dpi=220)
    gs = fig.add_gridspec(1, 3, width_ratios=[1, 1, 0.05], wspace=0.15)
    ax1 = fig.add_subplot(gs[0, 0])
    ax2 = fig.add_subplot(gs[0, 1])
    cax = fig.add_subplot(gs[0, 2])

    # Use imshow rather than vector contour polygons. This avoids hairline
    # artifacts in PDF viewers while preserving a smooth heat-map appearance.
    cf1 = ax1.imshow(
        M1n, origin="lower", extent=(0.0, 1.0, 0.0, 1.0),
        cmap="viridis", norm=norm, interpolation="bilinear", aspect="equal"
    )
    cf2 = ax2.imshow(
        M2n, origin="lower", extent=(0.0, 1.0, 0.0, 1.0),
        cmap="viridis", norm=norm, interpolation="bilinear", aspect="equal"
    )

    for ax, title in [(ax1, r"$|s_1(P(u,v))|$"), (ax2, r"$|s_2(P(u,v))|$")]:
        ax.set_title(title, fontsize=17, pad=8)
        ax.set_xlabel(r"$u$", fontsize=15)
        ax.set_ylabel(r"$v$", fontsize=15)
        ax.set_xlim(0.0, 1.0)
        ax.set_ylim(0.0, 1.0)
        ax.set_aspect("equal", adjustable="box")
        ax.set_xticks(np.linspace(0.0, 1.0, 6))
        ax.set_yticks(np.linspace(0.0, 1.0, 6))
        ax.tick_params(labelsize=10)

    # Mark the common zero with a white ring and a subtle black halo.
    for ax, size, lw in [(ax1, 105, 2.5), (ax2, 115, 2.5)]:
        ax.scatter(
            [SHARED_ZERO[0]], [SHARED_ZERO[1]],
            s=size * 1.12,
            facecolors="none",
            edgecolors="black",
            linewidths=lw + 1.0,
            alpha=0.45,
            zorder=7,
        )
        ax.scatter(
            [SHARED_ZERO[0]], [SHARED_ZERO[1]],
            s=size,
            facecolors="none",
            edgecolors="white",
            linewidths=lw,
            zorder=8,
        )

    # Shared colorbar with major ticks only: 0.0, 0.1, ..., 1.0.
    cbar = fig.colorbar(cf2, cax=cax)
    ticks = np.linspace(0.0, 1.0, 11)
    cbar.set_ticks(ticks)
    cbar.set_ticklabels([f"{t:.1f}" for t in ticks])
    cbar.minorticks_off()
    cbar.ax.minorticks_off()
    cbar.ax.yaxis.set_minor_locator(NullLocator())
    cbar.ax.tick_params(labelsize=10)

    png_path = output_dir / "zak_heatmaps_with_mathematical_definitions.png"
    pdf_path = output_dir / "zak_heatmaps_with_mathematical_definitions.pdf"
    fig.savefig(png_path, bbox_inches="tight", facecolor="white")
    fig.savefig(pdf_path, bbox_inches="tight", facecolor="white")
    return fig, (png_path, pdf_path)


if __name__ == "__main__":
    fig, paths = create_figure()
    for path in paths:
        print(f"Saved: {path}")
