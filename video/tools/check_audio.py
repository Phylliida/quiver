"""Verify each narration beat is audible in its rendered scene.
usage: python3 check_audio.py QUALITY_DIR   (e.g. 1080p30)"""
import sys, os, json, glob, subprocess, wave, re
ROOT = '/home/bepis/math/quiver-mutation/video'
q = sys.argv[1]
bad = 0; checked = 0
for tj in sorted(glob.glob(os.path.join(ROOT, 'timing', '*.json'))):
    sc = os.path.basename(tj)[:-5]
    vids = glob.glob(os.path.join(ROOT, 'mediadirs', sc, 'videos', '*', q, sc + '.mp4'))
    if not vids:
        continue
    for bid, st in json.load(open(tj)):
        with wave.open(os.path.join(ROOT, 'audio', bid + '.wav')) as w:
            d = w.getnframes() / w.getframerate()
        t0, t1 = st + 0.3, st + min(d, 4.0) - 0.2
        out = subprocess.run(['ffmpeg', '-nostats', '-ss', str(t0), '-t', str(max(t1 - t0, 0.5)), '-i', vids[0], '-vn',
                              '-af', 'volumedetect', '-f', 'null', '-'], capture_output=True, text=True).stderr
        m = re.search(r'mean_volume: (-?[0-9.]+) dB', out)
        mv = float(m.group(1)) if m else -99
        checked += 1
        if mv < -40:
            bad += 1; print('SILENT', sc, bid, 'at %.1f s' % st, 'mean %.1f dB' % mv)
print('checked', checked, 'beats;', bad, 'silent')
