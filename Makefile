die_walks.pdf: die_walks.tex appendix.tex
	latexmk -lualatex -interaction=nonstopmode -halt-on-error $<
	rm -f die_walks.aux
	rm -f die_walks.fdb_latexmk
	rm -f die_walks.fls
	rm -f die_walks.log
	rm -f die_walks.out

# The quick checks, about a minute in all.  The README lists the slower ones.
.PHONY: test
test:
	python3 compute.py test
	python3 verify_claims.py

.PHONY: clean
clean:
	latexmk -C die_walks.tex
