PYTHON ?= python3
LAKE := $(shell command -v lake 2>/dev/null || echo /opt/homebrew/bin/lake)
TECTONIC := $(shell command -v tectonic 2>/dev/null || echo /opt/homebrew/bin/tectonic)

.PHONY: all verify lean audit-lean paper clean

all: verify audit-lean paper

verify:
	"$(PYTHON)" src/verify_core_theorems.py --json data/metrics.json

lean:
	cd lean4 && "$(LAKE)" build

audit-lean:
	cd lean4 && "$(LAKE)" build AuditAxioms 2>&1 | tee /tmp/lean_audit_belyi_g3.log
	@! grep -E "sorryAx|ofReduceBool" /tmp/lean_audit_belyi_g3.log
	@rm -f /tmp/lean_audit_belyi_g3.log

paper:
	cd paper && "$(TECTONIC)" paper.tex

clean:
	rm -rf lean4/.lake src/__pycache__
