---
layout: page
title: RSS
permalink: /rss/
description: How to follow new blog posts with a feed reader.
---

To get new blog posts as they come out, paste this address into a feed reader such as Feedly or NetNewsWire:

<p><code id="feed">{{ '/feed.xml' | absolute_url }}</code></p>

<p><button id="copy" type="button">Copy address</button></p>

<script>
  document.getElementById('copy').onclick = async e => {
    const feed = document.getElementById('feed');
    try { await navigator.clipboard.writeText(feed.textContent); e.target.textContent = 'Copied'; }
    catch { getSelection().selectAllChildren(feed); e.target.textContent = 'Selected, now press copy'; }
  };
</script>
