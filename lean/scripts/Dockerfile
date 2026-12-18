# A Linux environment for the trusted checks of the formalization. `lake comparator` and
# `lake check` build the proofs inside a `bubblewrap` sandbox, which exists only on Linux.
FROM ubuntu:24.04
RUN apt-get update \
 && apt-get install -y --no-install-recommends bubblewrap ca-certificates curl git rsync \
 && rm -rf /var/lib/apt/lists/*
# Comparator must not run as a privileged user.
RUN useradd --create-home verifier
USER verifier
# Created here so that the Docker volume mounted on it belongs to the user `verifier`.
RUN mkdir -p /home/verifier/.cache
WORKDIR /home/verifier
RUN curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
      | sh -s -- -y --default-toolchain none
ENV PATH=/home/verifier/.elan/bin:$PATH
