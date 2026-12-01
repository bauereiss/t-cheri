# Build the gen_lemmas Sail plugin against the libsail of the Sail
# installation in SAIL_DIR (default: the development checkout ~/sail, built
# with "dune build" there).  The plugin must be loaded by the Sail executable
# of the same installation:
#
#   $(SAIL_DIR)/sail --plugin _build/default/sail_plugin_gen_lemmas.cmxs ...

SAIL_DIR ?= $(HOME)/sail
SAIL_LIB_PATH ?= $(SAIL_DIR)/_build/install/default/lib

build:
	OCAMLPATH=$(SAIL_LIB_PATH):$${OCAMLPATH} dune build sail_plugin_gen_lemmas.cmxs

clean:
	dune clean
