# The Seventh Light

[简体中文](PLAY.zh-CN.md) · [All 18 puzzles](https://zycxfyh.github.io/math-public/lights.html#levels) · [Lean](SeventhLight.lean)

Choose the number under each picture to play here on GitHub. Click any picture to take that position into the interactive board.

<a name="start"></a>

## Two pins are already in

Light every gold ring. Three corners of a rectangle in one colour light the fourth. Can you light 0 in **both** colours without touching it?

<a href="https://zycxfyh.github.io/math-public/lights.html?mask=0357&amp;a=0014&amp;b=0000#board"><img src="boards/start.svg" width="326" alt="Mint pins at 2 and 4. Lamps 0, 1, 6, 8 and 9 still need light."></a>

**Which mint pin will light 0?　[1](#one)　·　[6](#six)**

---

<a name="one"></a>

## You chose 1

No fourth corner appears. The labels 1, 2 and 4 stand for 0001, 0010 and 0100. No two add up to the third. To light 0, look for a third label whose bits equal the sum of the first two, column by column.

<a href="https://zycxfyh.github.io/math-public/lights.html?mask=0357&amp;a=0016&amp;b=0000#board"><img src="boards/one.svg" width="326" alt="Mint at 1, 2 and 4. Lamp 0 stays dark."></a>

**[Move the pin from 1 to 6](#six) · [Start over](#start)**

---

<a name="six"></a>

## You chose 6

The first square closes. Add the bits of 2 and 4. The result equals 6 plus 0. The dashed sides meet at the automatic light. Now put amber pins at 1 and 9.

<a href="https://zycxfyh.github.io/math-public/lights.html?mask=0357&amp;a=0054&amp;b=0202&amp;turn=b#board"><img src="boards/six.svg" width="326" alt="Mint lights 0 automatically. Amber pins at 1 and 9."></a>

**One amber pin left. Where will you put it?　[0](#zero)　·　[8](#eight)**

---

<a name="zero"></a>

## All seven lamps are on

The amber square closes at 8. You have a valid cover, but you touched 0. Swap the last pin for the automatic light and see what happens.

<a href="https://zycxfyh.github.io/math-public/lights.html?mask=0357&amp;a=0054&amp;b=0203#board"><img src="boards/zero.svg" width="326" alt="A pin on 0, automatic amber at 8."></a>

**[Move the pin to 8](#eight) · [Change the last move](#six)**

---

<a name="eight"></a>

## Two colours on the untouched lamp

Three mint pins at 2, 4, 6. Three amber pins at 1, 8, 9. Both colours force 0. The two squares have eight corners between them but only seven distinct vertices.

<a href="https://zycxfyh.github.io/math-public/lights.html?mask=0357&amp;a=0054&amp;b=0302#board"><img src="boards/eight.svg" width="326" alt="Two overlapping squares with one unpinned shared light at 0."></a>

**[Try puzzle 2](https://zycxfyh.github.io/math-public/lights.html?mask=035b#board) · [Why share 0?](https://zycxfyh.github.io/math-public/lights.html#geometry) · [Play again](#start)**

In four dimensions these squares are the cube vertices on two hyperplanes, $x_1+x_4=0$ and $x_2+x_3=0$. [How it works](README.md)
