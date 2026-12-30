# 第七盏灯

[English](PLAY.md) · [全部 18 题](https://zycxfyh.github.io/math-public/lights.zh.html#levels) · [Lean](SeventhLight.lean)

点击图下的数字，就能在 GitHub 里玩下去。点任意一张图，可以把当前局面带到交互灯盘。

<a name="start"></a>

## 已经插好了两枚钉子

点亮所有带金边的灯。同色点亮矩形的三个角，第四个角会自动亮起。能不能一次也不碰 0，却让它亮起**两种颜色**？

<a href="https://zycxfyh.github.io/math-public/lights.zh.html?mask=0357&amp;a=0014&amp;b=0000#board"><img src="boards/start.svg" width="326" alt="青色钉在 2、4，目标灯 0、1、6、8、9 还没亮。"></a>

**青色选哪一盏，能让 0 自己亮起来？　[1](#one)　·　[6](#six)**

---

<a name="one"></a>

## 青色选了 1

只有 1、2、4 亮着。把它们写成二进制，就是 0001、0010、0100。任意两个逐位相加，都得不到第三个。要补出 0，试试让第三个点恰好等于前两个点之和。

<a href="https://zycxfyh.github.io/math-public/lights.zh.html?mask=0357&amp;a=0016&amp;b=0000#board"><img src="boards/one.svg" width="326" alt="青色点了 1、2、4，0 没亮。"></a>

**[把 1 上的钉子移到 6](#six) · [重来](#start)**

---

<a name="six"></a>

## 青色选了 6

第一个方块合上了。把 2 和 4 的坐标逐位相加，恰好等于 6 和 0 的和。虚线交在自动点亮的灯上。现在给 1 和 9 插上橙色钉。

<a href="https://zycxfyh.github.io/math-public/lights.zh.html?mask=0357&amp;a=0054&amp;b=0202&amp;turn=b#board"><img src="boards/six.svg" width="326" alt="0 已自动亮起青色。橙色钉在 1、9。"></a>

**最后一枚橙色钉，你放在哪？　[0](#zero)　·　[8](#eight)**

---

<a name="zero"></a>

## 七盏灯都亮了

橙色自动补出了 8。你完成了覆盖，但碰了 0。把最后一枚钉子换到自动亮起的那盏灯上，看看会发生什么。

<a href="https://zycxfyh.github.io/math-public/lights.zh.html?mask=0357&amp;a=0054&amp;b=0203#board"><img src="boards/zero.svg" width="326" alt="0 有一枚橙色钉，8 自动点亮。"></a>

**[把钉子移到 8](#eight) · [退回上一步](#six)**

---

<a name="eight"></a>

## 没碰过的那盏灯，亮了两种颜色

青色点 2、4、6，橙色点 1、8、9。两种颜色都自动补出了 0。两个方块共有八个角，却只用了七个不同的顶点。

<a href="https://zycxfyh.github.io/math-public/lights.zh.html?mask=0357&amp;a=0054&amp;b=0302#board"><img src="boards/eight.svg" width="326" alt="两种颜色共用 0，0 没有插钉。"></a>

**[进入第二题](https://zycxfyh.github.io/math-public/lights.zh.html?mask=035b#board) · [为什么必须共用 0？](https://zycxfyh.github.io/math-public/lights.zh.html#geometry) · [再玩一次](#start)**

在四维空间里，这两个方块恰好是两个超平面截出的顶点集。它们的方程是 $x_1+x_4=0$ 和 $x_2+x_3=0$。[了解原理](README.md#中文)
