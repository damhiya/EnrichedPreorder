ROCQ ?= rocq
ROCQARGS := -w all -set 'Primitive Projections' -set 'Universe Polymorphism' -set 'Printing Universes'

PACKAGE := EnrichedPreorder
SRCS := $(sort $(shell find theories -type f -name '*.v'))

.NOTPARALLEL:
.PHONY: all all-quick clean FORCE

all: RocqMakefile
	$(MAKE) -f RocqMakefile all

all-quick: RocqMakefile
	$(MAKE) -f RocqMakefile vok

_RocqProject: FORCE
	@printf '%s\n' "-arg \"$(ROCQARGS)\"" "-Q theories $(PACKAGE)" $(SRCS) > "_RocqProject.tmp"
	@if cmp -s "_RocqProject.tmp" "_RocqProject"; then rm -f "_RocqProject.tmp"; else mv "_RocqProject.tmp" "_RocqProject"; fi

RocqMakefile: _RocqProject Makefile
	$(ROCQ) makefile -f _RocqProject -o RocqMakefile

%.vo: RocqMakefile FORCE
	$(MAKE) -f RocqMakefile $@

%.vok: RocqMakefile FORCE
	$(MAKE) -f RocqMakefile $@

clean:
	rm -f _RocqProject _RocqProject.tmp RocqMakefile RocqMakefile.conf .RocqMakefile.d
	find theories -type f \( -name '*.aux' -o -name '*.glob' -o -name '*.vo' -o -name '*.vok' -o -name '*.vos' \) -exec rm -f {} +
