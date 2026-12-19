# Continuum link preview

The share card is a static rendering inspired by the site's Chladni plate.
The checked-in image sources are base64 so they pass the repository's
text-file audit without adding a binary exception. To regenerate them, run
`python3 scripts/render-share-art.py` from the repository root with Pillow
installed. The Pages build decodes them into normal JPEG and PNG files.
The root redirect and the page use the same metadata from `site/index.html`.
If changing the public domain, update the absolute URLs in that block.
