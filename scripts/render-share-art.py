from PIL import Image
import math, base64
from pathlib import Path
from io import BytesIO
def make(w,h,icon=False):
 im=Image.new("RGB",(w,h)); pix=im.load()
 for j in range(h):
  y=(j+.5-h/2)/(h/2)
  for i in range(w):
   x=(i+.5-w/2)/(w/2)
   r=math.hypot(x,y)
   a,b=2.4*(x+.16*y),2.0*(y-.19*x)
   f=math.cos(4.4*a)*math.cos(5.1*b)-math.cos(5.1*a)*math.cos(4.4*b)
   g=math.exp(-18*abs(f))*(.85-.4*min(1,r))
   q=max(0,1-abs((f*5)%1-.5)*17)*.09
   mix=(math.tanh(5*(x+.48*y)) + 1)/2
   c=(62+173*mix,222-78*mix,220-89*mix)
   glow=max(0,1-r*.75)
   pix[i,j]=tuple(int(min(255,v+glow*12+(g+q)*d)) for v,d in zip((7,15,25),c))
 if icon:
  from PIL import ImageDraw
  d=ImageDraw.Draw(im);d.ellipse((31,31,148,148),outline="#65eeeb",width=5);d.arc((26,61,154,119),2,178,fill="#f4a294",width=5);d.ellipse((84,84,96,96),fill="#ebf9ff")
 return im
for file,im,fmt in [('continuum-card.jpg',make(1200,630),'JPEG'),('continuum-icon.png',make(180,180,True),'PNG')]:
 b=BytesIO()
 im.save(b,fmt,quality=88,optimize=True)
 Path('share',file+'.b64').write_bytes(base64.encodebytes(b.getvalue()))
 print(file,len(b.getvalue()))
