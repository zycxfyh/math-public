# 数学研究

**[打开中文图谱 ↗](https://zycxfyh.github.io/math-public/index.zh.html)** · [English](SHOWCASE.md) · [导读 PDF](../overview.zh-CN.pdf) · [论文索引](../preprints/README.md) · [精确结论](../CONTENTS.md) · [Lean 证明](../lean/README.md) · [版本历史](../history.md)

沿着图的边走，每一步只能换到一条有公共端点的边。如果从任意一条边出发，最多走三步就能到达其他所有边，这张图最多能有多少条边？

<p>
<a href="https://zycxfyh.github.io/math-public/cayley.zh.html"><picture>
  <source media="(max-width: 600px)" srcset="../atlas/figures/cayley-mobile.svg">
  <img src="../atlas/figures/cayley.svg" width="100%" alt="四个极值 Cayley 图。前两个有 21 个顶点、42 条边，后两个有 38 个顶点、114 条边。图下标出了各自的生成元。">
</picture></a>
</p>

在**有限连通阿贝尔 Cayley 图**中，若顶点度数至多为 4，最多有 **42** 条边。若度数至多为 6，最多有 **114** 条边。图中画出了这两种限制下全部四个极值同构类。放宽到一般图后，已有更大的例子。

[阅读 Erdős 第 934 题的研究范围和已有工作](../preprints/erdos934-abelian/README.md) · [度数上限 4 的证明](../lean/erdos934-abelian/proof/AbelianFourMainCandidate.lean) · [度数上限 6 的证明](../lean/erdos934-abelian/proof/AbelianSixMainCandidate.lean)

## 两只钟，谁先露馅？

把上面两张 21 点图当作钟面，从 0 出发。A 钟每步走 ±1 或 ±6，B 钟走 ±1 或 ±8，允许走回头路。六步后，两边恰好都有 440 种走法回到 0。**第七步呢？** 选一个答案进入实验。

[A 更多](https://zycxfyh.github.io/math-public/echo.zh.html?k=7&guess=A) · [还是平局](https://zycxfyh.github.io/math-public/echo.zh.html?k=7&guess=tie) · [B 更多](https://zycxfyh.github.io/math-public/echo.zh.html?k=7&guess=B)

<a href="https://zycxfyh.github.io/math-public/echo.zh.html?k=7&amp;first=7&amp;pair=22#fold"><img src="../atlas/figures/clock-fold.svg" width="100%" alt="两条回家的路线。第二行符号的累计和在第三步碰到高度 1，沿此折线翻转后半段，终点从 +5 变成 −3。点击亲手翻折。"></a>

**[▶ 看 96 秒数学短片](https://zycxfyh.github.io/math-public/film.zh.html)** · [亲手翻折图中路线](https://zycxfyh.github.io/math-public/echo.zh.html?k=7&first=7&pair=22#fold) · [给猜想找反例](https://zycxfyh.github.io/math-public/echo.zh.html#challenge)

现在把步长藏起来。[只问一次，能认出每只钟吗？](https://zycxfyh.github.io/math-public/detective.zh.html?n=25&k=7#board) 把你的问法拿去[同时挑战 22 种尺寸](https://zycxfyh.github.io/math-public/beyond.zh.html)。即使全对，故事也还没结束。

<details>
<summary>把这道题交给智能体</summary>

> 找出能在 22 种已知尺寸里认全每只钟的最短一问。再构造两只连通的钟，让它们直到这一步都给出相同回答。交出首次分歧的步数、两边计数和一份可复核的记录。

[本地工具和复现实例](../atlas/echo/README.md#中文) · [在网页上构造反例](https://zycxfyh.github.io/math-public/beyond.zh.html?k=17&limit=17#horizon) · [任意上限的 Lean 证明](../atlas/echo/Horizon.lean)

</details>

## 哪条假设被藏起来了？

**先猜对错。** 一张图至少有 55 个顶点，最小度至少为 3，而且没有诱导爪。它一定有六个两两相邻的顶点吗？爪由一个中心和三个互不相邻的邻点组成。

<details>
<summary>展开看 Lean 项目里的反例</summary>

取 14 个互不相连的四点完全图。56 个顶点的度数都是 3，每个顶点的邻点组成三角形，所以没有爪。每个团都在同一组内，至多有四个顶点。

缺少的条件是禁止出现两个顶点互不相交、彼此之间没有边的三角形。补上它，就能应用[六点团定理](../lean/p074-claw-seed-bound/README.md)。[检查原始反例](https://zycxfyh.github.io/math-public/clique.zh.html)

</details>

<details>
<summary>如果要求图连通，而且恰好有 55 个顶点呢？</summary>

<a href="https://zycxfyh.github.io/math-public/clique.zh.html?five=1&amp;ring=1"><img src="../atlas/figures/clique.svg" width="340" alt="11 组顶点换边后首尾相连。红色的两个三角形之间没有任何边。"></a>

取 11 个五点完全图，各删去一条边。把每组空出的右端点和下一组的左端点接起来，首尾成环。每个顶点的度数仍是 4。端点的三个组内邻点组成三角形，其余顶点的邻域只缺一条边，所以没有爪。跨组边不在任何三角形里，最大团只有四个顶点。

[核对这 110 条边](https://zycxfyh.github.io/math-public/clique.zh.html?five=1&ring=1)。这是由浏览器检查的补充构造。

</details>

[换一条条件试试](https://zycxfyh.github.io/math-public/clique.zh.html?drop=claw) · [打开全部四项实验](https://zycxfyh.github.io/math-public/experiments.zh.html)

**把四道题带到课堂上。** 用一张 A4 纸双面打印[中文题卡](../atlas/figures/challenges.zh-CN.pdf)或[英文题卡](../atlas/figures/challenges.pdf)，沿长边翻页，沿虚线裁开。背面有推理和实验二维码。改动参数后点击“保存图卡”，就能把自己的例子分享给同学。

## 从一个问题读起

| 问题 | 结论 | 源码 |
| --- | --- | --- |
| [四维立方体的哪些顶点集必须用四个超平面精确覆盖？](../preprints/p064-exact-cover4/README.md) | 恰好是只缺一个顶点的 16 个集合。超平面的并集与立方体顶点集的交必须等于指定集合。 | [Lean](../lean/p064-exact-cover4/OriginalCover4.lean) |
| [先手从多大的牌组开始必胜？](../preprints/hughes-normal65-onset/README.md) | 在正常玩法的有限牌组 (6,5) 游戏中，18 张牌时平局，从 19 张起先手必胜。 | [Lean](../lean/hughes-normal65-onset/RunGameZ/SharpOnsetFinal.lean) |
| [哪些二分图最难做平衡分割？](../preprints/p065-bipartite-profile/README.md) | 一侧的顶点数取不同值时，最优代价可能并列。均分成三组、代价取边数的三次方时，每组大小从 621 变到 622，最优位置也随之改变。 | [Lean](../lean/p065-bipartite-profile/ProfileRowArgmax.lean) |

[按学科浏览完整目录](../CONTENTS.md)，可查阅每项结论的假设、原始问题、已有工作及证据。[论文导读](../preprints/README.md)分别标明研究论文和技术说明，同一文献的历次修订归在一起。

## 交互图谱 Proof Atlas

输入问题编号、MSC 分类号或 Lean 声明名，定位到具体提交和源码行。也可以选择图中的边，检查任意一组四维立方体覆盖证书，或用整数运算重算平衡分割的最优值。

在完整的 Git 克隆中，使用 Python 3.11 或以上版本及 PyYAML，运行

```sh
python -B -m atlas build
python -B -m atlas find CubeCover4.original_needs_four_iff --json
```

打开 `_site/index.zh.html` 即可离线阅读全部论文 PDF 和 Lean 研究模块。在“追踪模块引用”中，从 `OriginalCover4` 到 `CoverTable` 有 17 条最短路径。点击行号可核对每一步的 `import`，也能反向查找哪些文件引用了这张表。

回访时打开[研究动态](https://zycxfyh.github.io/math-public/updates.zh.html)，按专题、[论文 PDF](https://zycxfyh.github.io/math-public/updates.zh.html?kind=pdf) 或 [Lean 源码](https://zycxfyh.github.io/math-public/updates.zh.html?kind=lean)筛选，或用阅读器[订阅 Atom](https://zycxfyh.github.io/math-public/updates.atom)。

目录支持中英文切换、查看归档后新增的声明、导出 [JSON](https://zycxfyh.github.io/math-public/catalog.json) 和 BibTeX。详见[使用说明](../atlas/README.md)。[中文](../overview.zh-CN.pdf)和[英文](../overview.pdf)导读的页脚均标有对应的研究版本。

### 第七盏灯

2 和 4 号灯已经亮起青色。同色点亮矩形的三个角，第四个角会自己亮。**下一枚钉子插在哪，才能不碰 0 就让它亮？**

<a href="../atlas/lights/PLAY.zh-CN.md"><img src="../atlas/lights/boards/start.svg" width="268" alt="青色钉在 2 和 4，方块的另外两个角是 0 和 6。点击进入 GitHub 版谜题。"></a>

**[选 1](../atlas/lights/PLAY.zh-CN.md#one)** · **[选 6](../atlas/lights/PLAY.zh-CN.md#six)** · [自由挑战 18 题](https://zycxfyh.github.io/math-public/lights.zh.html) · [这些解怎样验证](../atlas/lights/README.md#中文)

**试着少用一个超平面。** 打开四维立方体实验的[掩码 `0357`](https://zycxfyh.github.io/math-public/cube.zh.html?mask=0357&mode=minimum)。Lean 原始证书用 3 个超平面，覆盖的顶点互不重叠。改用两个经过原点的超平面，也能精确覆盖同样的 7 个顶点。网页补充计算比较了所有顶点集在这两种规则下的最小值。[查看方法和数据](../atlas/COVERS.md)

[在 GitHub 旋转查看 0357 模型](../atlas/figures/cube-0357.stl)，或[在三维视图里选择顶点](https://zycxfyh.github.io/math-public/cube.zh.html?mask=0357&mode=minimum&view=3d)。两个截集各有 3 颗独有的大球，共用的原点用方块表示。改变顶点集后可以导出自己的 STL 模型。

## 验证范围

[声明目录](../lean/formalization.yaml)记录各条 Lean 声明、依赖版本和历史验证信息。复查某次提交时，请同时核对[证明组](../lean/README.md)和[回放说明](../ci/README.md)。网页实验只计算有限实例，不运行 Lean 内核。部分应用涉及尚未编译的原始库接口，对应研究说明中有单独标注。

Zihan Xi 维护本研究集。ChatGPT 参与了数学研究、证明开发、检查和论文准备。Lean 的验收记录只覆盖相应假设和依赖版本下的具体声明。独立人工评审、成果优先权及从公开仓库重新回放均需另行确认。

## 引用与许可

请注明论文版本和证明的完整提交号，并保留原问题及相关工作的署名。[batch01](../history.md#batch01) 的[版本 DOI](https://doi.org/10.5281/zenodo.25774139) 仅指向当次归档。[系列 DOI](https://doi.org/10.5281/zenodo.25774138) 标识版本系列。

请参阅 [CITATION.cff](../CITATION.cff) 和[署名与许可](../NOTICE.md)。上游许可继续有效。公开访问不代表获得统一的再分发授权。
