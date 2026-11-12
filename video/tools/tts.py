"""Parse N[id] beats from script.md and synthesize each with Piper. Writes audio/<id>.wav and audio/beats.json
({id: {"text", "duration", "pause"}}). Usage: python3 tts.py [beat ids...]  (default: all). Cached by text."""
import re, sys, json, hashlib, subprocess, os, wave
ROOT = '/home/bepis/math/quiver-mutation/video'
VOICE = os.environ.get('VOICE', 'en_US-lessac-high')
LENGTH = os.environ.get('LENGTH_SCALE', '1.0')
FIX = [('Brüstle', 'Brustle'), ('c-vector', 'c vector'), ('c-vectors', 'c vectors'), ('Speyer-Thomas', 'Speyer Thomas'),
       ('mutation-acyclic', 'mutation acyclic'), ('mutation-equivalent', 'mutation equivalent'), ('yes-certificate', 'yes certificate')]

def beats():
    out = {}
    for line in open(os.path.join(ROOT, 'script.md')):
        m = re.match(r'^N\[([a-z0-9]+)\]: (.*)$', line.strip())
        if not m: continue
        bid, text = m.groups(); pause = 0.0
        pm = re.search(r'\[PAUSE (\d+(?:\.\d+)?)\]', text)
        if pm: pause = float(pm.group(1)); text = text.replace(pm.group(0), '').strip()
        out[bid] = dict(text=text, pause=pause)
    return out

def synth(bid, text):
    spoken = text
    for a, b in FIX: spoken = spoken.replace(a, b)
    h = hashlib.sha1((VOICE + LENGTH + spoken).encode()).hexdigest()[:12]
    wav = os.path.join(ROOT, 'audio', f'{bid}.wav'); stamp = wav + '.hash'
    if os.path.exists(wav) and os.path.exists(stamp) and open(stamp).read() == h: return wav
    txt = os.path.join(ROOT, 'audio', f'{bid}.txt'); open(txt, 'w').write(spoken + '\n')
    cmd = ['env', '-u', 'LD_LIBRARY_PATH', '/nix/store/7c1q0i9p2zv0cmdgrdd8aziy56mpjbna-piper-tts-1.8.0/bin/piper', '-m',
           os.path.join(ROOT, 'voices', VOICE + '.onnx'), '-f', wav, '-i', txt, '--sentence-silence', '0.3',
           '--length-scale', LENGTH]
    subprocess.run(cmd, check=True, capture_output=True)
    open(stamp, 'w').write(h); return wav

def dur(wav):
    with wave.open(wav) as w: return w.getnframes() / w.getframerate()

if __name__ == '__main__':
    os.makedirs(os.path.join(ROOT, 'audio'), exist_ok=True)
    B = beats(); want = sys.argv[1:] or list(B)
    jpath = os.path.join(ROOT, 'audio', 'beats.json')
    meta = json.load(open(jpath)) if os.path.exists(jpath) else {}
    for bid in want:
        wav = synth(bid, B[bid]['text'])
        meta[bid] = dict(text=B[bid]['text'], pause=B[bid]['pause'], duration=dur(wav))
        print(bid, round(meta[bid]['duration'], 2), '+pause', B[bid]['pause'])
    json.dump(meta, open(jpath, 'w'), indent=1)
