die_walks.pdf: die_walks.tex appendix.tex
	latexmk -lualatex -interaction=nonstopmode -halt-on-error $<
	rm die_walks.aux
	rm die_walks.fdb_latexmk
	rm die_walks.fls
	rm die_walks.log
	rm die_walks.out

# The quick checks, two to three minutes in all.  The README lists the slower ones.
.PHONY: test
test:
	python3 compute.py test
	python3 divisibility.py test
	python3 verify_claims.py

.PHONY: clean
clean:
	latexmk -C die_walks.tex
	rm -f dpow
