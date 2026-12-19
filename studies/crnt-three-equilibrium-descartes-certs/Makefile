CC ?= cc
CFLAGS_BASE := -std=c11 -pedantic -Wall -Wextra -Werror
SRC := src/crnt_sturm_cert.c
PY := python3

.PHONY: all check test bench san lean clean

all: crnt_O3

crnt_O3: $(SRC)
	$(CC) $(CFLAGS_BASE) -O3 $(SRC) -o $@

crnt_san: $(SRC)
	$(CC) $(CFLAGS_BASE) -O1 -g -fsanitize=address,undefined $(SRC) -o $@

check: crnt_O3
	$(PY) -I -B python/verify_crnt_roots.py --check
	$(PY) -I -B python/verify_crnt_roots.py --emit-c-vectors
	./crnt_O3 --selftest
	./crnt_O3 < fixtures/c_vectors.txt > fixtures/c_actual.txt
	diff fixtures/c_actual.txt fixtures/c_expected.txt

test: crnt_O3
	$(PY) -I -B tests/test_crnt_roots.py

bench: crnt_O3
	./crnt_O3 --bench

san: crnt_san
	ASAN_OPTIONS=detect_leaks=1 ./crnt_san --selftest
	ASAN_OPTIONS=detect_leaks=1 ./crnt_san < fixtures/c_vectors.txt > fixtures/c_san_actual.txt
	diff fixtures/c_san_actual.txt fixtures/c_expected.txt

lean:
	cd lean && lake build
	cd lean && lake env leanchecker --fresh CrntThreeEquilibriumCert

clean:
	rm -f crnt_O3 crnt_san fixtures/c_actual.txt fixtures/c_san_actual.txt
	rm -rf lean/.lake
