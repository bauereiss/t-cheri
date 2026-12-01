# Attempt to work with either sail from opam or built from repo in SAIL_DIR
ifneq ($(SAIL_DIR),)
# Use sail repo in SAIL_DIR
SAIL:=$(SAIL_DIR)/sail
export SAIL_DIR
else
# Use sail from opam package
SAIL_DIR:=$(shell opam config var sail:share)
SAIL:=sail
endif

LEM = lem

LEM_SRCS = capabilities.lem cheri_axioms.lem concurrency_interface_state.lem
ISA_TARGETS = Capabilities.thy Cheri_axioms.thy Concurrency_interface_state.thy
ISA_PATHS = $(addprefix ../isabelle/,$(ISA_TARGETS))

all: $(ISA_PATHS)

$(ISA_PATHS) &: $(LEM_SRCS)
	$(LEM) -isa -lib Sail=$(SAIL_DIR)/src/gen_lib -outdir ../isabelle $^
	# Records over machine-word types (physical addresses) need "overloaded"
	sed -i -e 's/^record( */record (overloaded) (/' ../isabelle/Cheri_axioms.thy
	# Lem only annotates 'pa with its sort (from "Size 'pa") where it occurs as
	# a machine word length, not as a parameter of the isa/isa_trace records.
	sed -i -e "s/'pa,/'pa::len,/g" ../isabelle/Cheri_axioms.thy ../isabelle/Concurrency_interface_state.thy
