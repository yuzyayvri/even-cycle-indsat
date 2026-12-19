CXX := env -u NIX_LDFLAGS -u NIX_CFLAGS_LINK -u NIX_CFLAGS_COMPILE g++
CXXFLAGS := -O3 -std=c++20 -Wall -Wextra -Wpedantic

.PHONY: all clean test

all: verify_indsat

verify_indsat: verify_indsat.cpp
	$(CXX) $(CXXFLAGS) verify_indsat.cpp -o verify_indsat

selftest: selftest.cpp verify_indsat
	$(CXX) $(CXXFLAGS) selftest.cpp -o selftest

test: selftest
	./selftest

clean:
	rm -f verify_indsat selftest *.cert *.tmp
