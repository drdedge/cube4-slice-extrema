BUILD_DIR ?= /tmp/cube4_build
PDF        := $(BUILD_DIR)/paper.pdf
PDFLATEX   ?= pdflatex

.PHONY: all pdf check clean

all: pdf

pdf:
	@mkdir -p $(BUILD_DIR)
	@command -v $(PDFLATEX) >/dev/null 2>&1 || { echo "ERROR: $(PDFLATEX) not found"; exit 1; }
	$(PDFLATEX) -interaction=nonstopmode -halt-on-error -output-directory=$(BUILD_DIR) paper.tex
	$(PDFLATEX) -interaction=nonstopmode -halt-on-error -output-directory=$(BUILD_DIR) paper.tex
	@echo "Built $(PDF)"

check:
	bash check.sh

clean:
	rm -f $(BUILD_DIR)/paper.aux $(BUILD_DIR)/paper.log $(BUILD_DIR)/paper.out $(BUILD_DIR)/paper.toc $(BUILD_DIR)/paper.pdf
