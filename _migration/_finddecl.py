import os, re
V2 = r'C:\Users\xingg\Desktop\命运计划\Fate-world-prediction\FateWorld\FateV2'
for dp, _, fs in os.walk(V2):
    for f in fs:
        if not f.endswith('.lean'):
            continue
        p = os.path.join(dp, f)
        stack = []
        for line in open(p, encoding='utf-8'):
            m = re.match(r'^\s*namespace\s+(\S+)', line)
            if m:
                stack.append(m.group(1)); continue
            if re.match(r'^\s*end(\s|$)', line) and stack:
                stack.pop(); continue
            if re.match(r'^\s*(?:structure|def|abbrev)\s+DeclGraph\b', line):
                rel = os.path.relpath(p, V2)
                print(f'  {".".join(stack)}.DeclGraph   [{rel}]')
            if re.match(r'^\s*(?:structure|def|abbrev)\s+IsFirstPos\b', line):
                rel = os.path.relpath(p, V2)
                print(f'  {".".join(stack)}.IsFirstPos   [{rel}]')
            if re.match(r'^\s*(?:structure|def|abbrev)\s+closureN\b', line):
                rel = os.path.relpath(p, V2)
                print(f'  {".".join(stack)}.closureN   [{rel}]')