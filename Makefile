PYTHON ?= python3
PANDOC ?= pandoc
LEAN ?= lean
LEANCHECKER ?= leanchecker
LAKE ?= lake
MODULES := ExactJets FourCycle BinaryCancellation LiftCongruence Polarization ParameterSpan CoefficientDescent

MATHLIB_MODULES := CoefficientDescent Rescaling PadicRescaling ExactJets SeriesImage SeriesLines BoxSpan QuadraticTest BoxDescent
CM_MODULES := CMCorrection ThetaAddition CMParameters FrobErrors FrobForm CMForm Frame FrameInverse FrameConverse CMImage CMCriterion FourCycle CMFourCycle
GRH ?= .lake/packages/GRH
GRH_REV := d2b019fd1a88c07003e3c33d0c2e890bf5d7190e

.PHONY: check check-lean check-mathlib check-cm html
check:
	$(PYTHON) check_couplings.py
	$(PYTHON) integral_jets.py
	$(PYTHON) verify_jets.py
	$(PYTHON) check_binary.py
	$(PYTHON) audit_lattice.py

check-lean:
	@set -eu; out=$$(mktemp -d); trap 'rm -f "$$out"/*.olean* "$$out"/*.ir "$$out"/*.ir.sig; rmdir "$$out"' EXIT; \
	    for mod in $(MODULES); do \
	        LEAN_PATH="$$out" $(LEAN) -DwarningAsError=true -o "$$out/$$mod.olean" "$$mod.lean"; \
	    done; \
	    for mod in $(MODULES); do \
	        LEAN_PATH="$$out" $(LEANCHECKER) $(if $(FRESH),--fresh) -v "$$mod"; \
	    done

check-mathlib:
	$(LAKE) build Shtuki
	LEAN_NUM_THREADS=1 $(LAKE) env $(LEANCHECKER) -v $(MATHLIB_MODULES)

# Use the upstream workspace's own pinned Mathlib and Tau Ceti environment.
check-cm: check-mathlib
	@set -eu; \
	    test "$$(git -C "$(GRH)" rev-parse HEAD)" = "$(GRH_REV)" || \
	        { echo "Set GRH to a checkout of riemann-hypothesis at $(GRH_REV)"; exit 1; }; \
	    git -C "$(GRH)" diff --quiet HEAD -- src lake-manifest.json lakefile.toml lean-toolchain; \
	    deps=$$(cd "$(GRH)" && $(LAKE) env printenv LEAN_PATH); \
	    out=$$(mktemp -d); trap 'rm -f "$$out"/*.olean* "$$out"/*.ir "$$out"/*.ir.sig; rmdir "$$out"' EXIT; \
	    export LEAN_PATH="$$out:$$PWD/.lake/build/lib/lean:$$deps"; \
	    for mod in $(CM_MODULES); do \
	        echo "Checking $$mod"; \
	        $(LEAN) --tstack=400000 -DwarningAsError=true -o "$$out/$$mod.olean" "$$mod.lean"; \
	    done; \
	    for mod in $(CM_MODULES); do $(LEANCHECKER) -v "$$mod"; done

html: absolute-shtuki.html inert-jets.html verification.html lattice-audit.html

# Keep the source links readable on GitHub and the HTML links usable offline.
%.html: %.md templates/header.html Makefile
	sed -e 's/](absolute-shtuki\.md/](absolute-shtuki.html/g' \
	    -e 's/](inert-jets\.md/](inert-jets.html/g' \
	    -e 's/](verification\.md/](verification.html/g' \
	    -e 's/](lattice-audit\.md/](lattice-audit.html/g' "$<" | \
	    $(PANDOC) --standalone --from=markdown --to=html5 --math-method=mathml \
	    --include-in-header=templates/header.html --output="$@"
