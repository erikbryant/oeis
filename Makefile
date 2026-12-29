TEMP = $(addprefix die_walks., aux fdb_latexmk fls log out pdf)

die_walks.pdf: die_walks.tex
	latexmk -lualatex -interaction=nonstopmode -halt-on-error $<
	rm -f $(TEMP)

# The quick checks, two to three minutes in all.  The README lists the slower ones.
.PHONY: test
test:
	python3 compute.py test
	python3 divisibility.py test
	python3 verify_claims.py

.PHONY: clean
clean:
	rm -f $(TEMP) dpow
