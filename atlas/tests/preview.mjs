// Regenerate the static link preview from the actual order-38 Cayley graph.
import assert from 'node:assert/strict';
import fs from 'node:fs';
import { chromium } from 'playwright-core';

const site = new URL('../../_site/', import.meta.url);
const out = new URL('../../_print/', import.meta.url);
const bin = process.env.CHROME_BIN;
const browser = await chromium.launch(bin ? {executablePath:bin} : {channel:'chrome'});
try {
  const page = await browser.newPage({viewport:{width:1280,height:640},deviceScaleFactor:1});
  const vector = name => fs.readFileSync(new URL(name + '.svg', site), 'utf8');
  const graph = vector('graph-2');
  assert.equal(graph.match(/<circle /g).length,38);
  assert.equal(graph.match(/M[\d.]+,[\d.]+L/g).length,114);
  await page.setContent(`<!doctype html><html lang="en"><meta charset="utf-8">
  <style>
  * { box-sizing:border-box }
  body { margin:0; color:#112f30; background:#fbfaf4; font-family:Georgia,serif }
  section { position:absolute; inset:64px 0 64px 78px; width:574px; display:flex; flex-direction:column }
  header, footer { display:flex; align-items:center; font:23px Consolas,monospace; color:#105f55 }
  header { font-weight:bold; letter-spacing:2px; gap:18px }
  header svg { width:58px; height:58px }
  h1 { margin:74px 0 28px -5px; font:normal 116px/1 Georgia,serif; letter-spacing:-4px; word-spacing:4px }
  p { margin:0; font:35px/1.45 'Segoe UI',Arial,sans-serif; color:#355554; letter-spacing:-.5px }
  footer { margin-top:auto; justify-content:space-between; border-top:2px solid #b7c9bf; padding-top:24px }
  footer i { color:#9b3f25; font-style:normal }
  figure { margin:0; position:absolute; width:540px; top:24px; right:46px; text-align:center }
  figure svg { display:block; width:540px; height:540px }
  figcaption { margin-top:8px; font:italic 25px/1.2 Georgia,serif; color:#105f55 }
  </style>
  <section><header>${vector('mark')} MATHEMATICS</header>
  <h1>Proof Atlas</h1><p>Explore research papers, Lean proofs<br>and interactive examples.</p>
  <footer><i>Zihan Xi</i> zycxfyh / math-public</footer></section>
  <figure>${graph}<figcaption>38 vertices &nbsp; · &nbsp; 114 edges &nbsp; · &nbsp; line diameter 3</figcaption></figure></html>`);
  await page.evaluate(() => document.fonts.ready);
  assert.ok(await page.evaluate(() => document.querySelector('p').offsetHeight <= 110));
  fs.mkdirSync(out, {recursive:true});
  const png = await page.screenshot({type:'png'});
  assert.ok(png.length < 1_000_000);
  fs.writeFileSync(new URL('preview.png', out), png);
  console.log('Review _print/preview.png before replacing atlas/figures/preview.png');
} finally { await browser.close(); }
