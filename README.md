# ConDiS Studio and cryptography manual

From the repository root, render the Verso manual and start Studio with:

```sh
scripts/docs-studio.sh
```

Open [Studio](http://127.0.0.1:8080/studio) and choose **Documentation**, or open the
[manual](http://127.0.0.1:8080/docs/) directly. Pass `--port 8081` to use another port.

`scripts/docs-studio.sh --render-only` writes the standalone multipage site to
`.lake/build/docs/html-multi/`. To check the Lean documentation without rendering HTML,
run `lake build ConDiSDocs.Contents`.
