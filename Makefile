.PHONY: bootstrap proofs check docs clean

bootstrap:
	sh scripts/bootstrap.sh

proofs:
	sh scripts/run.sh dune build --root . @proofs

check: proofs
	sh scripts/run.sh python3 scripts/check.py

docs: proofs
	sh scripts/run.sh sh scripts/docs.sh

clean:
	sh scripts/run.sh dune clean --root .
