export CUDA_VISIBLE_DEVICES :=
export OPENBLAS_NUM_THREADS := 1
export OMP_NUM_THREADS := 1
export PYTHONDONTWRITEBYTECODE := 1
STRICT = -std=c11 -O3 -Wall -Wextra -Werror -pedantic -Icsrc
SAN = -g -fsanitize=address,undefined -fno-omit-frame-pointer -fno-sanitize-recover=all -no-pie
CORE = csrc/continuum_wave.c csrc/geometry.c csrc/spectral.c csrc/nulls.c
HEADERS = $(wildcard csrc/*.h)
TESTS = $(wildcard tests/*.c)
PYTHON ?= python3

.PHONY: all check sanitize clean replay inputs
all: build/libwave.so build/wave

build:
	mkdir -p build

build/libwave.so: $(CORE) $(HEADERS) | build
	$(CC) $(STRICT) -fPIC -shared $(CORE) -lm -o $@

build/wave: $(CORE) $(HEADERS) csrc/cli.c | build
	$(CC) $(STRICT) $(CORE) csrc/cli.c -lm -o $@

build/test: $(CORE) $(HEADERS) $(TESTS) | build
	$(CC) $(STRICT) $(CORE) $(TESTS) -lm -o $@

build/test-san: $(CORE) $(HEADERS) $(TESTS) | build
	$(CC) $(STRICT) $(SAN) $(CORE) $(TESTS) -lm -o $@

sanitize: build/test-san
	ASAN_OPTIONS=detect_leaks=1 UBSAN_OPTIONS=halt_on_error=1 ./build/test-san

check: all build/test sanitize
	./build/test
	$(PYTHON) -I -B scripts/exact_q_continuum_wave_oracle.py > build/oracle
	$(PYTHON) -I -O -B scripts/exact_q_continuum_wave_oracle.py > build/optimized
	$(PYTHON) -I -B -W error scripts/exact_q_continuum_wave_oracle.py > build/warnings
	cmp build/oracle build/optimized
	cmp build/oracle build/warnings
	cat build/oracle
	$(PYTHON) -I -B -m unittest discover -s tests
	$(PYTHON) -I -O -B -m unittest discover -s tests
	$(PYTHON) -I -B -W error -m unittest discover -s tests
	$(PYTHON) -I -B scripts/tables.py | cmp RESULTS.md -
	$(PYTHON) -I -B scripts/pareto.py | cmp fixtures/pareto.svg -
	test -z "$$(find . -name __pycache__ -print -quit)"

# Reports every local replay input that is missing, unpinned or changed.
inputs:
	$(PYTHON) -I -B scripts/inputs_lock.py

# Refuses to start unless every input matches inputs.lock.json, then checks
# each extracted table against the measured run before analysing it.
replay: all
	$(PYTHON) -I -B -W error scripts/run_all_datasets_continuum_wave.py

clean:
	rm -f build/wave build/libwave.so build/test build/test-san build/oracle build/optimized build/warnings
