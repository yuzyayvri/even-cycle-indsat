CXX ?= g++
CXXFLAGS ?= -O3 -std=c++20 -Wall -Wextra
OMPFLAGS ?= -fopenmp -pthread

TARGETS := sweep_sym sweep_choi_grid sweep_gm_spectrum sweep_sparse sweep_z2z3d_fast gamma_d_witness sa_search

.PHONY: all clean

all: $(TARGETS)

$(TARGETS): %: %.cpp bitset_graph.hpp families.hpp
	$(CXX) $(CXXFLAGS) $(OMPFLAGS) $< -o $@

clean:
	rm -f $(TARGETS)
