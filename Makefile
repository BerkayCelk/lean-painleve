.PHONY: build sorry audit checker check numerics paper

# PYTHONPATH is cleared because a sourced ROS setup injects broken pytest plugins.
# Any Python with numpy, matplotlib and pytest works: make numerics PYTHON=python3
PYTHON ?= $(or $(wildcard $(HOME)/.venvs/painleve/bin/python),python3)
PY = env -u PYTHONPATH $(PYTHON)

build:
	lake build

sorry:
	@if grep -rn --include='*.lean' -E '\bsorry\b' LeanPainleve LeanPainleve.lean; then \
		echo "sorry found"; exit 1; fi
	@echo "no sorry"

audit:
	@lake env lean Audit.lean > .lake/audit.txt || { cat .lake/audit.txt; exit 1; }
	@python3 scripts/check_axioms.py < .lake/audit.txt

# One process per module, two at a time: `leanchecker LeanPainleve` loads Mathlib once per module, all
# at the same time, and runs out of memory.
checker:
	ls LeanPainleve/*.lean | sed 's|/|.|; s|\.lean$$||' | xargs -P 2 -n 1 lake env leanchecker
	@echo "olean re-check ok"

numerics:
	$(PY) -m pytest -q -p no:cacheprovider tests
	$(PY) numerics/run_regions.py
	$(PY) numerics/run_explain.py
	$(PY) numerics/run_modes.py
	$(PY) numerics/run_orbits.py
	$(PY) numerics/run_arm.py
	$(PY) numerics/run_spatial.py

paper:
	python3 paper/make_snippets.py
	cd paper && tectonic main.tex
	cd paper2 && tectonic main.tex
	cd paper3 && tectonic main.tex
	cd paper123 && tectonic main.tex
	cd paper4 && tectonic main.tex
	cd paper5 && tectonic main.tex

check: build sorry audit checker
