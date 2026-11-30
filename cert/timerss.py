#!/usr/bin/env python3
"""usage: timerss.py OUTFILE cmd...  -> runs cmd, writes 'wall_s maxrss_kB' (max RSS of the largest child) to OUTFILE."""
import sys, subprocess, time, resource
t = time.time(); rc = subprocess.call(sys.argv[2:])
open(sys.argv[1], "w").write("%.1f %d\n" % (time.time() - t, resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss))
sys.exit(rc)
