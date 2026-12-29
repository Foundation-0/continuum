# Continuum link preview

The share card is a still of one of the site's figures: the 600-cell, a solid in
four dimensions, cast into two.
The checked-in image sources are base64 so they pass the repository's
text-file audit without adding a binary exception. To regenerate them, run
`python3 scripts/render-share-art.py` from the repository root with Pillow
installed. The Pages build decodes them into normal JPEG and PNG files.
The root redirect and the page use the same metadata from `site/index.html`.
The Pages build replaces the address in that block with the one GitHub Pages
reports, so a new domain needs no edit here.
