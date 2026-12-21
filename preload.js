const { contextBridge, ipcRenderer } = require('electron');

contextBridge.exposeInMainWorld('sbDesktop', {
  toggleFullscreen: () => ipcRenderer.invoke('toggle-fullscreen'),
});
