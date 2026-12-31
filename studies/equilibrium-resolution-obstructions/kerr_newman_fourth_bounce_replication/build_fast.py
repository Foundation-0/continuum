"""Optional lower precision diagnostic. Send stdout to the compiler."""
from pathlib import Path
import re
source=Path(__file__).with_name("evolution.cpp").read_text()
source=source.replace("long double","double").replace("stold(","stod(")
source=re.sub(r'(?<=[0-9.])L\b','',source)
source=re.sub(r'\b(cos|sin|exp|sqrt|hypot|pow|acos|asin|log1p|log|tan|lround)l\(',r'\1(',source)
print(source)
