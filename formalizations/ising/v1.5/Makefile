OUT ?= run
export JOBS ?= 2
export EXT_JOBS ?= 1
export LEAN_NUM_THREADS ?= 2
export PYTHONDONTWRITEBYTECODE := 1
.PHONY: all inspect base extension finite spectral regenerate
all: spectral
inspect:
	bash inspect.sh
base: inspect
	bash scripts/verify.sh "$(OUT)"
	bash scripts/omit.sh > "$(OUT)/omit.log" 2>&1
extension: base
	bash extend.sh "$(OUT)"
spectral: extension
	bash spectral.sh "$(OUT)"
regenerate: inspect
	bash regenerate.sh
finite: inspect
	bash scripts/finite.sh
