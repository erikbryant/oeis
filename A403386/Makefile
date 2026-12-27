die_walks.pdf: die_walks.tex
	latexmk -lualatex -interaction=nonstopmode -halt-on-error $<

.PHONY: clean
clean:
	latexmk -C die_walks.tex