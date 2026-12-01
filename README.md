# ConDiS manual

The manual states what Lean proves about ConDiS, and what it does not. Its pages are under
`docs/`, written in [Verso](https://github.com/leanprover/verso). Each Lean excerpt on a page
is compared with the source file when the manual is built.

Render the manual and start the app:

```sh
scripts/docs-studio.sh
```

Open <http://127.0.0.1:8080> and choose **Show proofs** in the top bar, or open
<http://127.0.0.1:8080/docs/> directly. Pass `--port 8081` to use another port.

- `scripts/docs-studio.sh --render-only` writes the pages to `.lake/build/docs/html-multi/`
  and does not start the app. The app serves that folder at `/docs/`. To serve the manual from
  another folder, set the environment variable `CONDIS_DOCS` to it.
- `lake build ConDiSDocs.Contents` checks the pages without writing HTML.

Like the rest of the project, the manual is a work in progress.
