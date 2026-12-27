#!/usr/bin/env bash
set -eu
umask 077
cd "$(dirname "$0")"
export TZ=UTC LC_ALL=C.UTF-8 PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
export TMPDIR="$PWD" TEXMFVAR="$PWD/cache" TEXMFCONFIG="$PWD/config" XDG_CACHE_HOME="$PWD/cache"
export SOURCE_DATE_EPOCH=1798358684 FORCE_SOURCE_DATE=1
/usr/bin/python3 -IB diagram.py
for pass in 1 2; do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode proof.tex > "build-$pass.log"
done
pdfinfo proof.pdf
