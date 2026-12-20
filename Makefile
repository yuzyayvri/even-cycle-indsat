.PHONY: all verify selftest search verify-data lean paper clean

all: verify selftest search verify-data

verify:
	$(MAKE) -C src/verify

selftest:
	$(MAKE) -C src/verify test

search:
	$(MAKE) -C src/search

verify-data: verify
	@set -e; \
	count=0; \
	for f in data/known/*.txt data/candidates/*.txt; do \
		case "$$f" in */gamma_d_add_witnesses.txt) continue ;; esac; \
		k=$$(sed -n '1,3p' "$$f" | grep -oE '(Target:[[:space:]]*C_?[0-9]+|C[0-9]+-indsat)' | head -n1 | grep -oE '[0-9]+' || true); \
		if [ -z "$$k" ]; then \
			k=$$(basename "$$f" | grep -oE '_C[0-9]+' | head -n1 | grep -oE '[0-9]+' || true); \
		fi; \
		if [ -z "$$k" ]; then \
			echo "ERROR: could not determine target cycle length for $$f" >&2; \
			exit 1; \
		fi; \
		./src/verify/verify_indsat --k "$$k" --quiet "$$f"; \
		count=$$((count + 1)); \
	done; \
	echo "Verified $$count/$$count graph files."

lean:
	cd lean && lake build

paper:
	cd paper && pdflatex -interaction=nonstopmode main.tex && bibtex main && pdflatex -interaction=nonstopmode main.tex && pdflatex -interaction=nonstopmode main.tex

clean:
	$(MAKE) -C src/verify clean
	$(MAKE) -C src/search clean
	rm -f paper/*.aux paper/*.bbl paper/*.blg paper/*.log paper/*.out paper/*.toc paper/*.fls paper/*.fdb_latexmk paper/*.synctex.gz
