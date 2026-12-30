// Produce review copies without overwriting any dated guide in the repository root.
import assert from 'node:assert/strict';
import fs from 'node:fs';
import { fileURLToPath } from 'node:url';
import { chromium } from 'playwright-core';

const site = new URL('../../_site/', import.meta.url);
const out = new URL('../../_print/', import.meta.url);
const data = JSON.parse(fs.readFileSync(new URL('catalog.json', site), 'utf-8'));
const bin = process.env.CHROME_BIN;
const browser = await chromium.launch(bin ? {executablePath:bin} : {channel:'chrome'});
try {
  fs.mkdirSync(out, {recursive:true});
  const page = await browser.newPage({locale:'en-US'});
  await page.emulateMedia({media:'print'});
  for (const [source, file] of [
    ['overview.html', 'overview.pdf'], ['overview.zh.html', 'overview.zh-CN.pdf'],
  ]) {
    await page.goto(new URL(source, site).href);
    await page.evaluate(() => document.fonts.ready);
    const sheets = await page.evaluate(() => [...document.querySelectorAll('.sheet')].map(s => ({
      count: s.querySelectorAll('article').length,
      excess: Math.max(s.scrollHeight - s.clientHeight, s.scrollWidth - s.clientWidth),
      footer: s.querySelector('.sheet-bottom').textContent,
      missing: [...s.querySelectorAll('img')].filter(img => !img.naturalWidth).length,
      invalid: [...s.querySelectorAll('a')].filter(a => !a.href.startsWith('https://')).length,
    })));
    assert.equal(sheets.reduce((sum,s) => sum+s.count,0), data.totals.families);
    for (const sheet of sheets) {
      assert.equal(sheet.invalid + sheet.missing, 0);
      assert.ok(sheet.footer.includes(data.revision.slice(0,10)));
      assert.ok(sheet.excess <= 1, 'Page overflow. Review the summaries and fonts.');
    }
    const bytes = await page.pdf({preferCSSPageSize:true, printBackground:true, tagged:true, outline:true});
    const pages = bytes.toString('latin1').match(/\/Type\s*\/Page\b/g)?.length;
    assert.equal(pages, sheets.length, 'Unexpected page break in PDF');
    fs.writeFileSync(new URL(file, out), bytes);
    console.log(fileURLToPath(new URL(file, out)), pages, 'pages at', data.revision.slice(0,10));
  }
} finally {
  await browser.close();
}
