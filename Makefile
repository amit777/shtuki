PYTHON ?= python3
PANDOC ?= pandoc
LEAN ?= lean
LEANCHECKER ?= leanchecker
LAKE ?= lake
MODULES := ExactJets FourCycle BinaryCancellation LiftCongruence Polarization ParameterSpan CoefficientDescent

.PHONY: check check-lean check-mathlib html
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
	$(LAKE) env $(LEANCHECKER) -v CoefficientDescent Rescaling PadicRescaling

html: absolute-shtuki.html inert-jets.html verification.html lattice-audit.html

# Keep the source links readable on GitHub and the HTML links usable offline.
%.html: %.md templates/header.html Makefile
	sed -e 's/](absolute-shtuki\.md)/](absolute-shtuki.html)/g' \
	    -e 's/](inert-jets\.md)/](inert-jets.html)/g' \
	    -e 's/](verification\.md)/](verification.html)/g' \
	    -e 's/](lattice-audit\.md)/](lattice-audit.html)/g' "$<" | \
	    $(PANDOC) --standalone --from=markdown --to=html5 --math-method=mathml \
	    --include-in-header=templates/header.html --output="$@"
