PYTHON ?= python3
PANDOC ?= pandoc
LEAN ?= lean
LEANCHECKER ?= leanchecker

.PHONY: check check-lean html
check:
	$(PYTHON) check_couplings.py
	$(PYTHON) integral_jets.py
	$(PYTHON) verify_jets.py
	$(PYTHON) check_binary.py

check-lean:
	@set -eu; out=$$(mktemp -d); trap 'rm -f "$$out"/*.olean*; rmdir "$$out"' EXIT; \
	    $(LEAN) -DwarningAsError=true -o "$$out/ExactJets.olean" ExactJets.lean; \
	    $(LEAN) -DwarningAsError=true -o "$$out/BinaryCancellation.olean" BinaryCancellation.lean; \
	    for mod in ExactJets BinaryCancellation; do \
	        LEAN_PATH="$$out" $(LEANCHECKER) $(if $(FRESH),--fresh) -v "$$mod"; \
	    done

html: absolute-shtuki.html inert-jets.html verification.html

# Keep the source links readable on GitHub and the HTML links usable offline.
%.html: %.md templates/header.html Makefile
	sed -e 's/](absolute-shtuki\.md)/](absolute-shtuki.html)/g' \
	    -e 's/](inert-jets\.md)/](inert-jets.html)/g' \
	    -e 's/](verification\.md)/](verification.html)/g' "$<" | \
	    $(PANDOC) --standalone --from=markdown --to=html5 --math-method=mathml \
	    --include-in-header=templates/header.html --output="$@"
