"""Concatenate rendered scenes into the final video and write captions.
usage: python3 assemble.py QUALITY_DIR (e.g. 480p15 or 1920p30) OUT.mp4"""
import sys, os, json, subprocess, re, textwrap
ROOT = '/home/bepis/math/quiver-mutation/video'
ORDER = [('ch1', 'Title'), ('ch1', 'Hook'), ('ch1', 'Twins'), ('ch1', 'Roadmap'),
         ('cards', 'Chap2'), ('ch2', 'CVectors'), ('ch2', 'SpeyerThomas'), ('ch2', 'Receipt'),
         ('cards', 'Chap3'), ('ch3', 'Companion'), ('ch3', 'KeyFact'), ('ch3', 'Moves'), ('disk', 'DiskScene'),
         ('ch3', 'Descent'), ('ch3', 'Soundness'), ('ch3', 'Algorithm'),
         ('cards', 'Chap4'), ('ch4', 'Miss'), ('ch4', 'Strip'), ('ch4', 'TheoremM'), ('ch4flow', 'FlowSteps'), ('ch4flow', 'FlowConserve'),
         ('ch4flow', 'FlowExtremal'), ('ch4flow', 'SliceChamber'), ('ch4', 'Stuck'),
         ('ch4', 'Walk'),
         ('cards', 'Chap5'), ('ch56', 'Halt'),
         ('cards', 'Chap6'), ('ch_fast', 'FastIntro'), ('ch_fast', 'ProperOrders'), ('ch_fast', 'Selection'),
         ('ch_fast', 'SlowDescent'), ('ch_fast', 'NumbersGame'), ('ch_fast', 'FastCorrect'),
         ('cards', 'Chap7'), ('ch56', 'Status'), ('ch56', 'Recap'),
         ('cards', 'Appendix'), ('ch4', 'Toolkit'), ('ch4', 'ProofM'), ('ch56', 'EndCard')]
qdir, out = sys.argv[1], sys.argv[2]

def dur(f):
    return float(subprocess.check_output(['ffprobe', '-v', 'error', '-show_entries', 'format=duration', '-of',
                                          'csv=p=0', f]).decode())

def beats_text():
    t = {}
    for line in open(os.path.join(ROOT, 'script.md')):
        m = re.match(r'^N\[([a-z0-9]+)\]: (.*)$', line.strip())
        if m:
            t[m.group(1)] = re.sub(r'\s*\[PAUSE [0-9.]+\]', '', m.group(2)).strip()
    return t

files, missing = [], []
for mod, sc in ORDER:
    f = os.path.join(ROOT, 'mediadirs', sc, 'videos', mod, qdir, sc + '.mp4')
    if not os.path.exists(f):
        missing.append(f); continue
    files.append((sc, f))
if missing:
    print('MISSING:', *missing, sep='\n  ')
lst = os.path.join(ROOT, 'concat.txt')
open(lst, 'w').write(''.join("file '%s'\n" % f for _, f in files))
# re-encode to a uniform stream (audio may be absent in silent scenes)
norm = []
for sc, f in files:
    g = os.path.join(ROOT, 'norm', qdir, sc + '.mp4'); os.makedirs(os.path.dirname(g), exist_ok=True)
    if not os.path.exists(g) or os.path.getmtime(g) < os.path.getmtime(f):
        has_audio = subprocess.run(['ffprobe', '-v', 'error', '-select_streams', 'a', '-show_entries', 'stream=index',
                                    '-of', 'csv=p=0', f], capture_output=True).stdout.strip() != b''
        cmd = ['ffmpeg', '-v', 'error', '-y', '-i', f]
        if not has_audio:
            cmd += ['-f', 'lavfi', '-i', 'anullsrc=r=48000:cl=mono', '-shortest']
        cmd += ['-c:v', 'libx264', '-preset', 'medium', '-crf', '18', '-pix_fmt', 'yuv420p', '-r', '30',
                '-c:a', 'aac', '-ar', '48000', '-ac', '1', '-b:a', '160k', g]
        subprocess.run(cmd, check=True)
    norm.append((sc, g))
open(lst, 'w').write(''.join("file '%s'\n" % g for _, g in norm))
raw = out.replace('.mp4', '.raw.mp4')
subprocess.run(['ffmpeg', '-v', 'error', '-y', '-f', 'concat', '-safe', '0', '-i', lst, '-c', 'copy', raw], check=True)
# loudness-normalize the narration (-16 LUFS, peaks below -1.5 dBTP); video stream copied
subprocess.run(['ffmpeg', '-v', 'error', '-y', '-i', raw, '-c:v', 'copy', '-af', 'loudnorm=I=-16:TP=-1.5:LRA=11',
                '-c:a', 'aac', '-b:a', '160k', '-ar', '48000', '-movflags', '+faststart', out], check=True)
os.remove(raw)
# captions
texts = beats_text(); srt = []; t0 = 0.0; idx = 1
def ts(x):
    h = int(x // 3600); m = int(x % 3600 // 60); s = x % 60
    return '%02d:%02d:%06.3f' % (h, m, s)
import wave
for sc, g in norm:
    tj = os.path.join(ROOT, 'timing', sc + '.json')
    if os.path.exists(tj):
        for bid, st in json.load(open(tj)):
            text = texts[bid]
            with wave.open(os.path.join(ROOT, 'audio', bid + '.wav')) as w:
                d = w.getnframes() / w.getframerate()
            sents = re.split(r'(?<=[.?!])\s+', text)
            chunks = []
            for s_ in sents:
                k = -(-len(s_) // 80)                       # number of chunks, balanced lengths
                chunks += textwrap.wrap(s_, -(-len(s_) // k) + 10) if k > 1 else [s_]
            total = sum(len(c) for c in chunks); cur = t0 + st
            for c in chunks:
                dd = d * len(c) / total
                srt.append('%d\n%s --> %s\n%s\n' % (idx, ts(cur).replace('.', ','), ts(cur + dd).replace('.', ','),
                                                   '\n'.join(textwrap.wrap(c, 46 if len(c) <= 46 else -(-len(c) // 2) + 6))))
                idx += 1; cur += dd
    t0 += dur(g)
open(out.replace('.mp4', '.srt'), 'w').write('\n'.join(srt))
print('wrote', out, 'duration %.1f s' % t0, 'captions', idx - 1)
