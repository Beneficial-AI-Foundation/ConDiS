<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/logo-dark.svg">
    <img src="assets/logo-light.svg" alt="ConDiS" width="420">
  </picture>
</p>

<p align="center">
  <b>Conditional disclosure of secrets.</b><br>
  Lock a secret under a policy. It opens when the policy's conditions are met.
</p>

> [!NOTE]
> **Work in progress.**

<p align="center">
  <a href="https://beneficial-ai-foundation.github.io/ConDiS/"><b>Try the recorded demo</b></a>
  &nbsp;·&nbsp;
  <a href="https://codespaces.new/Beneficial-AI-Foundation/ConDiS">Run it in GitHub Codespaces</a>
  &nbsp;·&nbsp;
  <a href="https://beneficial-ai-foundation.github.io/ConDiS/docs/">Read the manual</a>
</p>

<p align="center">
  <img src="assets/lock-secret.png" width="860"
       alt="The Lock Secret page: a policy opened by two signatures or after 24 hours">
</p>

A policy states the conditions under which a secret is disclosed.

**Atomic policies**

- **Signature**: a named authority signs the blob of the secret.
- **Time**: a waiting time has elapsed since the secret was locked.
- **Commitment**: a committed value is opened and equals, or differs from, a given value.
- **Private Proof**: a party proves knowledge of a code without revealing it.
- **Public Proof**: a party publishes a code, or the answer to a puzzle.

**Composed policies**

- **Time after Signature**: a waiting time has elapsed after an authority signed.
- **Time after Reveal**: a waiting time has elapsed after a public proof was given.
- **Hash-Locked Swap**: an authority signs and a public proof is given, or a waiting time has
  elapsed.
- **Escrow with Timeout**: two authorities sign, or a waiting time has elapsed.
- **Multi-Factor Release**: a waiting time has elapsed, and either a commitment is opened or a
  private proof is given.
- **Quorum**: two of three authorities sign.
- **Vault Recovery**: a private proof is given, or a waiting time has elapsed and two of three
  authorities sign.

Custom policies combine conditions with *and*, *or*, *k of n* and time gates.

ConDiS is written in Lean 4 and comes with proofs about its design that Lean has checked.

## What is proved

> [!NOTE]
> **In progress.** This list, and the statements behind it, are still to be reviewed.

213 theorems, checked by Lean, with no `sorry`.

- **About the code that runs:** the policy logic and the policy editor.
  - Example: every edit keeps the policy well-formed.
- **About a mathematical model:** secret sharing and the disclosure protocol.
  - Example: if the policy is not satisfied, the shares reveal nothing about the secret.
- **Not yet proved:** that the cryptography the program runs matches the mathematical model.

The exact statements are in the [manual](https://beneficial-ai-foundation.github.io/ConDiS/docs/),
also a work in progress. In the app, **Show proofs** opens it.

## Run it locally

```sh
lake exe cache get && lake build
.lake/build/bin/condis-studio --port 8080     # then open http://127.0.0.1:8080
```

To have the manual behind **Show proofs** as well, start the app with `scripts/docs-studio.sh`,
which renders the manual first. Its pages are in `docs/`, written in
[Verso](https://github.com/leanprover/verso).

Apache License 2.0. Copyright (c) 2026 Beneficial AI Foundation.
