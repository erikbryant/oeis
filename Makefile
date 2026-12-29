die_walks.pdf: die_walks.tex
	latexmk -lualatex -interaction=nonstopmode -halt-on-error $<
	rm die_walks.aux
	rm die_walks.fdb_latexmk
	rm die_walks.fls
	rm die_walks.log
	rm die_walks.out

.PHONY: clean
clean:
	latexmk -C die_walks.tex
