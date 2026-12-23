#!/bin/sh
# Install a git pre-commit hook that runs `make check`.
set -e
cd "$(git rev-parse --show-toplevel)"
mkdir -p .git/hooks
cat > .git/hooks/pre-commit <<'EOF'
#!/bin/sh
set -e
cd "$(git rev-parse --show-toplevel)"
make check
EOF
chmod +x .git/hooks/pre-commit
echo "pre-commit hook installed (.git/hooks/pre-commit -> make check)"
