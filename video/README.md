# Explainer video: "Is This Quiver Secretly Acyclic?"

- `script.md`: narration (lines `N[id]`) and storyboard.
- `scenes/`: Manim Community 0.22 scenes (`common.py` shared style/helpers; `ch1.py` … `ch56.py`, `disk.py`, `cards.py`).
- `tools/`: data and audio generators (`hyper3.py` + `disk_norm.py` tessellation data, `descent_data.py`, `tts.py` Piper narration, `trace3.py`, `facts.py`).
- `render.sh QUALITY file.py Scene…` renders scenes in parallel (QUALITY = ql | qm | final), `assemble.py 1080p30 out.mp4` concatenates them and writes `out.srt`.

Rebuild from scratch:

```
python3 tools/hyper3.py && python3 tools/disk_norm.py && python3 tools/descent_data.py   # data/
python3 tools/tts.py                                                                   # audio/ (needs voices/en_US-lessac-high.onnx)
./render.sh final ch1.py Title Hook Twins Roadmap   # … and the other scene files
python3 assemble.py 1080p30 quiver_acyclicity_explainer.mp4
```

Piper must run with `LD_LIBRARY_PATH` unset (handled in tts.py). Manim and TeX come from `nix shell nixpkgs#manim nixpkgs#texliveMedium`.
