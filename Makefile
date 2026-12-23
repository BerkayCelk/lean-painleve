.PHONY: build sorry audit check

build:
	lake build

sorry:
	@if grep -rn --include='*.lean' -E '\bsorry\b' LeanPainleve LeanPainleve.lean; then \
		echo "sorry found"; exit 1; fi
	@echo "no sorry"

audit:
	@if [ -f Audit.lean ]; then lake env lean Audit.lean; \
	else echo "Audit.lean not present yet"; fi

check: build sorry audit
