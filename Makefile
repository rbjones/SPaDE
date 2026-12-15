# SPaDE Project Makefile

# Synthetic Philosophy and Deductive Engineering

# The build has three stages, recorded in docs/admin/ampd013.md. Stages 1 and 2
# are built once into $(PPDIR)/bld/db and shared by every worktree; stage 3 is
# per worktree. make in a new worktree creates spade.polydb in that worktree
# (see spade.ldd), as a child of the shared rbjhol.polydb. The database name is
# spade in every worktree, and there is deliberately no
# $(PPDIR)/bld/db/spade.polydb for it to clash with.

PPDBDIR := $(PPDIR)/bld/db

ifeq ($(PPDIR),)
$(error PPDIR is not set. Set it to the ProofPower repository root, source the ProofPower dev_env script, then source ./spade_env.sh. See docs/admin/ampd013.md)
endif

.PHONY: all build clean current ppdb-clean pa di dk kr test help

# Default target
default: test

# Component targets with argument passthrough
pa-%:
	$(MAKE) -C docs -f tlci001.mkf $*

kr-%:
	$(MAKE) -C kr -f krci001.mkf $*

dk-%:
	$(MAKE) -C dk -f dkci001.mkf $*

di-%:
#	$(MAKE) -C di $*

mcp-%:
	$(MAKE) -C mcp -f mcpci001.mkf $*

# Shorthand targets
di: di-all
dk: dk-all
kr: kr-all
mcp: mcp-all
pa: pa-all

# Check
check: spade.ldd pa-check kr-check # dk-check mcp-check di-check

# Build
build: check pa-build kr-build mcp-build # dk-build di-build

# Testing
test: build pa-test kr-test mcp-test # dk-test di-test

# Cleanup
clean: pa-clean kr-clean mcp-clean # dk-clean di-clean

# spade.ldd ProofPower database for SPaDE project

# Deletes this worktree's stage 3 output and the shared stage 2 output, so that
# the next build rebuilds rbjhol.polydb for EVERY worktree. Manual only - it is
# not part of clean, and must not be added to any automatic target.
ppdb-clean:
	rm -f spade.ldd rbjhol.ldd spade.polydb $(PPDBDIR)/rbjhol.polydb

# Stages 1 and 2, once for the whole install. Idempotent: does nothing if the
# shared parent database is already there, so a fresh worktree does not rebuild
# it. The container build invokes this target.
rbjhol.ldd: $(PPDBDIR)/rbjhol.polydb
	touch $@

$(PPDBDIR)/rbjhol.polydb:
	rm -f retro/rbjhol.ldd retro/maths_egs.ldd
	$(MAKE) -C retro -f retro.mkf rbjhol.ldd

# Stage 3, local to this worktree, and dependent on the parent artifact itself
# rather than on a per-worktree sentinel.
spade.ldd: $(PPDBDIR)/rbjhol.polydb
	pp_make_database -f -p rbjhol spade
	touch $@
# Help
help:
	@echo "SPaDE Project - Synthetic Philosophy and Deductive Engineering"
	@echo ""
	@echo "Available targets:"
	@echo ""
	@echo "  all		   - Build and test everything)"
	@echo ""
	@echo "  di            - Build deductive intelligence"
	@echo "  dk            - Build deductive kernel"
	@echo "  kr            - Build knowledge repository"
	@echo "  mcp           - Build MCP subsystem"
	@echo "  pa            - Build PA subsystem"
	@echo ""
	@echo "Component-specific targets:"
	@echo "  di-<target>   - Run <target> in di directory"
	@echo "  dk-<target>   - Run <target> in dk directory"
	@echo "  kr-<target>   - Run <target> in kr directory"
	@echo "  mcp-<target>  - Run <target> in mcp directory"
	@echo "  pa-<target>   - Run <target> in pa directory"
	@echo ""
	@echo "ProofPower databases (see docs/admin/ampd013.md):"
	@echo "  rbjhol.ldd    - Build stages 1-2 into $(PPDIR)/bld/db, once for the"
	@echo "                  install. Does nothing if the parent is present."
	@echo "  spade.ldd     - Build this worktree's spade.polydb on the shared"
	@echo "                  parent. Run from the worktree root."
	@echo "  ppdb-clean    - Manual only. Deletes the shared parent, so the next"
	@echo "                  build rebuilds it for every worktree."
	@echo ""
	@echo "Common operations:"
	@echo "  build         - Build all components"
	@echo "  test          - Run all tests"
	@echo "  clean         - Clean all builds"
	@echo ""
	@echo "Examples:"
	@echo "  make dk-test    # Run tests in dk directory"
	@echo "  make kr-clean   # Clean kr directory"
