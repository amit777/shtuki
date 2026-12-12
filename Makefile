PYTHON ?= python3
PANDOC ?= pandoc

.PHONY: check html
check:
	$(PYTHON) check_couplings.py
	$(PYTHON) integral_jets.py
	$(PYTHON) verify_jets.py

html: absolute-shtuki.html inert-jets.html

# Keep the source links readable on GitHub and the HTML links usable offline.
%.html: %.md templates/header.html Makefile
	sed -e 's/](absolute-shtuki\.md)/](absolute-shtuki.html)/g' \
	    -e 's/](inert-jets\.md)/](inert-jets.html)/g' "$<" | \
	    $(PANDOC) --standalone --from=markdown --to=html5 --math-method=mathml \
	    --include-in-header=templates/header.html --output="$@"
