"""Создаёт значки приложений: буква S градиентом на тёмном фоне.
Запуск: python tools/make_logo.py (нужен pillow, шрифт DejaVuSans-Bold или Arial Bold).
Готовые файлы уже лежат в проекте; скрипт нужен, только если хотите изменить рисунок."""
import base64
import io
import os
import re

from PIL import Image, ImageDraw, ImageFont

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BG = (14, 8, 30)
PINK, VIOLET = (255, 95, 162), (123, 63, 228)


def font(px):
    for name in ("DejaVuSans-Bold.ttf", "arialbd.ttf", "Arial Bold.ttf", "segoeuib.ttf"):
        try:
            return ImageFont.truetype(name, px)
        except OSError:
            pass
    raise SystemExit("не найден жирный шрифт")


def logo(size, rounded=True):
    k = 4
    n = size * k
    img = Image.new("RGBA", (n, n), BG + (255,))
    f = font(int(n * .92))
    box = f.getbbox("S")
    gw, gh = box[2] - box[0], box[3] - box[1]
    mask = Image.new("L", (n, n), 0)
    ImageDraw.Draw(mask).text(((n - gw) / 2 - box[0], (n - gh) / 2 - box[1]), "S", font=f, fill=255)
    g = Image.new("RGB", (n, n))
    px = g.load()
    for y in range(n):
        for x in range(n):
            t = (x + y) / (2 * n)
            px[x, y] = tuple(int(PINK[i] + (VIOLET[i] - PINK[i]) * t) for i in range(3))
    g = g.convert("RGBA")
    g.putalpha(mask)
    img = Image.alpha_composite(img, g).resize((size, size), Image.LANCZOS)
    if rounded:
        m = Image.new("L", (n, n), 0)
        ImageDraw.Draw(m).rounded_rectangle([0, 0, n - 1, n - 1], radius=int(n * .22), fill=255)
        img.putalpha(m.resize((size, size), Image.LANCZOS))
    return img


def main():
    big = logo(1024)
    os.makedirs(os.path.join(ROOT, "docs"), exist_ok=True)
    big.save(os.path.join(ROOT, "docs", "logo.png"))
    big.resize((512, 512), Image.LANCZOS).save(os.path.join(ROOT, "pc", "icon.png"))
    big.save(os.path.join(ROOT, "pc", "icon.ico"), sizes=[(s, s) for s in (16, 24, 32, 48, 64, 128, 256)])

    res = os.path.join(ROOT, "tv", "app", "src", "main", "res")
    for folder, px in (("mdpi", 48), ("hdpi", 72), ("xhdpi", 96), ("xxhdpi", 144), ("xxxhdpi", 192)):
        d = os.path.join(res, f"mipmap-{folder}")
        os.makedirs(d, exist_ok=True)
        big.resize((px, px), Image.LANCZOS).save(os.path.join(d, "ic_launcher.png"))

    # баннер для главного экрана Android TV (320x180 dp, кладём 640x360)
    W, H = 640, 360
    banner = Image.new("RGB", (W, H))
    d = ImageDraw.Draw(banner)
    for y in range(H):
        t = (y / H) ** 0.9
        d.line([(0, y), (W, y)], fill=tuple(int(a + (b - a) * t) for a, b in ((0x2a, 0x0e), (0x0e, 0x08), (0x5c, 0x1e))))
    lg = logo(220)
    banner.paste(lg, (50, 70), lg)
    d.text((296, 128), "ScreenCast", font=font(46), fill=(243, 234, 255))
    d.text((300, 195), "TV", font=font(30), fill=(182, 109, 255))
    bd = os.path.join(res, "drawable-nodpi")
    os.makedirs(bd, exist_ok=True)
    banner.save(os.path.join(bd, "banner.png"))

    # значок окна программы: вшиваем в screen_cast.py
    buf = io.BytesIO()
    logo(128).save(buf, "PNG", optimize=True)
    b64 = base64.b64encode(buf.getvalue()).decode()
    p = os.path.join(ROOT, "pc", "screen_cast.py")
    src = open(p, encoding="utf-8").read()
    src = re.sub(r'^LOGO_B64 = ".*?"', f'LOGO_B64 = "{b64}"', src, count=1, flags=re.M)
    open(p, "w", encoding="utf-8").write(src)
    print("готово")


if __name__ == "__main__":
    main()
