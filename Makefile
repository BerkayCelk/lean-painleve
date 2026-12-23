.PHONY: build sorry audit checker check numerics

# PYTHONPATH is cleared because a sourced ROS setup injects broken pytest plugins.
PY = env -u PYTHONPATH $(HOME)/.venvs/painleve/bin/python

build:
	lake build

sorry:
	@if grep -rn --include='*.lean' -E '\bsorry\b' LeanPainleve LeanPainleve.lean; then \
		echo "sorry found"; exit 1; fi
	@echo "no sorry"

audit:
	@if [ -f Audit.lean ]; then lake env lean Audit.lean; \
	else echo "Audit.lean not present yet"; fi

checker:
	lake env leanchecker LeanPainleve
	@echo "olean re-check ok"

numerics:
	$(PY) -m pytest -q -p no:cacheprovider tests
	$(PY) numerics/run_regions.py

check: build sorry audit checker
