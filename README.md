# Git-TG.NEWS Runner

Runs a configurable news collector on a ten-minute schedule. This repository stores the runner code and workflow. The workflow reads the live feed settings and delivery state from a separate private repository, and emits aggregate counters in public logs.

The RSS preview and Telegram permission check are read-only. The collector uses GitHub Actions Secrets for its credentials.
