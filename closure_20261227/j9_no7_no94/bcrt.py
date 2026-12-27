from crt_job import *
from b_sym import bread
fs=bread()
for i in range(1,4):run(f'crtB{i}',fs[0],fs[i],1)
