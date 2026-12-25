#!/usr/bin/env python3
"""Investigate the 24 zero hits of No. 63 collinear at mu=2, checking mu=3, 5, 7!"""
from fractions import Fraction
import sys
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
from check_no63 import no63_Pe

print("=== CHECK NO. 63 COLLINEAR AT mu = 3 AND mu = 5 ===")
# Group the 24 hits by (e35, e36)
for e35, e36 in [(-1,-1), (1,-1), (-1,1), (1,1)]:
    for e45, e46, e56 in [(-1,-1,-1), (1,1,1)]:
        e = [e35, e36, e45, e46, e56]
        r2 = [no63_Pe(2,1,1,e)[0]!=0, no63_Pe(1,2,1,e)[0]!=0, no63_Pe(1,1,2,e)[0]!=0, no63_Pe(Fraction(1,2),Fraction(1,2),Fraction(1,2),e)[0]!=0]
        r3 = [no63_Pe(3,1,1,e)[0]!=0, no63_Pe(1,3,1,e)[0]!=0, no63_Pe(1,1,3,e)[0]!=0, no63_Pe(Fraction(1,3),Fraction(1,3),Fraction(1,3),e)[0]!=0]
        r5 = [no63_Pe(5,1,1,e)[0]!=0, no63_Pe(1,5,1,e)[0]!=0, no63_Pe(1,1,5,e)[0]!=0, no63_Pe(Fraction(1,5),Fraction(1,5),Fraction(1,5),e)[0]!=0]
        print(f"  e={e}: mu=2:{r2} | mu=3:{r3} | mu=5:{r5}")
